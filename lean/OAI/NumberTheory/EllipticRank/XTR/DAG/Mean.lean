module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Safe

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open Coins Tally Classical

/-- A liftable AE bound via legal null indicators. -/
private theorem ae {S : NSA.Obj} [Testable S] [Nonempty S] [HFinite S]
    {f r : S → G.R} (lf : Legal f) (lr : Legal r) (e : ravg r = 0)
    (p : ∀ s, 0 ≤ r s) {c : G.R} (h : ∀ s, r s < 1 → f s ≤ c) :
    ravg f ≤ c := by
  obtain ⟨s,k⟩ := lf.exists_max
  let m := max (f s - c) 0
  have m0 : 0 ≤ m := le_max_right ..
  have t : ravg f ≤ c + m * ravg r := by
    focus_sum +prob
    intro j
    rcases lt_or_ge (r j) 1 with g|g
    · exact (h j g).trans (le_add_of_nonneg_right (mul_nonneg m0 (p _)))
    · exact (k j).trans (sub_le_iff_le_add'.mp ((le_max_left ..).trans
        (le_mul_of_one_le_right m0 g)))
  simpa [e] using t

variable {m o : ℤˢ} {n : ℕˢ} {I : NSA.Obj.{0}} [Testable I] [Testable (Coins n)]
variable {a b : ℕˢ → I → I}

include v

/-- Midpoint execution, with one seed string per run. The estimate is
averaged over strings and pointwise in nodes. -/
theorem ensemble (idc : V.IDC iterCap) (nc : n ≤ iterCap) (mn : G.Mod n)
    (mx : FitsZ G m) (mo : G.Mod o)
    (la : Legal a) (lb : Legal b) {X : I → O.Flag} (lx : Legal X)
    (bx : ∀ i, (X i).ZOn o (o+m)) :
    ∃ Y : ℕˢ → I → Coins n → O.Flag, Legal Y ∧
      (∀ t i s, (Y t i s).ZOn o (o+m)) ∧
      (∀ i s, Y 0 i s = X i) ∧
      ∀ t < n, ∀ i, ravg (fun s =>
        (Y (t+1) i s).d ((Y t (a t i) s).mid (Y t (b t i) s))) ≤ O.dim.sqrt := by
  obtain ⟨x,l,rx⟩ := v.encode mx lx bx
  obtain ⟨y,h⟩ := v.trail mx idc nc la lb l (fun i => (rx i).ready)
  obtain ⟨ok,lo,p,c⟩ := safe mn h (fun i => (rx i).clean)
  have ly : Legal y := h.leg
  let z t i s := if ok t i s then y (min t n) i s else x i
  have lz : Legal z := by legal
  have rz t i s : v.Ready m (z t i s) := by
    unfold z; split; exact h.ready ..; exact (rx i).ready
  have cz t i s : v.clean (z t i s) := by
    unfold z; split
    · exact c _ _ _ ‹_›
    · exact (rx i).clean
  let Y t i s := (rz t i s).decode (cz t i s) mx o mo
  have lY : Legal Y := by legal
  have read t i s : v.Reads (z t i s) m o (Y t i s) := (rz ..).reads _ _ _ _
  have rd t (k : t ≤ n) i s (g : ok t i s) : v.Reads (y t i s) m o (Y t i s) := by
    simpa only [z,min_eq_left k,ite_eq_left g] using read t i s
  refine ⟨Y,lY,fun _ _ _ => (read ..).box,fun i s => ?_,fun t k i => ?_⟩
  · have ze : z 0 i s = x i := by simp [z,h.zero]
    exact (read ..).unique (ze.symm ▸ rx i)
  · let bad t i s : G.R := if ok t i s then 0 else 1
    have lb' : Legal bad := by legal
    have bp t i s : 0 ≤ bad t i s := by unfold bad; split; rfl; norm_num
    refine ae (r := fun s => bad t (a t i) s + bad t (b t i) s + bad (t+1) i s)
      (by legal) (by legal) ?_ (fun s => add_nonneg (add_nonneg (bp ..) (bp ..)) (bp ..))
      (fun s g => ?_)
    · rw [ravg_add (by legal) (by legal),ravg_add (by legal) (by legal)]
      simp [bad,p]
    · obtain ⟨A,B,C⟩ : ok t (a t i) s ∧ ok t (b t i) s ∧ ok (t+1) i s := by
        unfold bad at g; split_ifs at g <;> norm_num at g; exact ⟨‹_›,‹_›,‹_›⟩
      exact near_round mx (rd t k.le _ s A) (rd t k.le _ s B) (choices s t)
        (h.step t k i s ▸ rd (t+1) (by standardize with k; omega) _ s C)

end OAI.NumberTheory.RankCircuits.XTR.Vertical
