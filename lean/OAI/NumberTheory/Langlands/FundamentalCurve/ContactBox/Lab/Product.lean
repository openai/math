module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Outlet
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.BoxLaws

/-! The finished box over an outlet. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set Function _root_.MeasureTheory Filter TimeGroup _root_.Topology
open LocalLaw hiding scale scale_one scale_pos scale_inv scale_mul continuous_scale
open Street

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    {S : Site K} {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    {I : Type} [Fintype I]

namespace Lab

variable (L : Lab S I) (O : Outlet S D)

def edge (p : Label D I) := L.test p.i p.j (O.write p.f)

def box (w : Shape I) : Box D w.size where
  L := (L.B.b w).L
  cube := (L.B.b w).cube
  cube_law := (L.B.b w).law
  test p := (L.edge O p).act w
  commute _ _ := (L.tests_commute ..).map (Action.ev w)

lemma box_axis (w : Shape I) (i t) :
    (L.box O w).axis i t = (L.B.b w).axis i t :=
  (L.B.b w).cut i t

lemma erode {u w : Shape I} (W : u.Slice w) :
    Nonempty ((L.box O w).Erosion (L.box O u) W.i W.a W.b) := by
  let h := L.B.fits W
  refine ⟨{ lift := L.B.lift W
            bottom := h.bot.trans (L.box_axis ..).symm
            top := h.top.trans (L.box_axis ..).symm
            gap_lift := h.gap_lift
            cube := ?_
            img := ?_
            pre := ?_ }⟩
  · intro s hs
    rw [L.box_axis,L.box_axis,← h.bot,← h.top]
    exact (Brick.fits_cube h hs).trans (sup_comm ..)
  · intro p x
    rw [L.box_axis,← h.bot]
    exact ((L.edge O p).img W x).trans (sup_comm ..)
  · intro p x
    rw [L.box_axis,← h.top]
    exact ((L.edge O p).pre W x).trans (inf_comm ..)

omit [Fintype I] in
lemma valid (p : Label D I) (he : p.i = p.j) : (O.write p.f).Away :=
  (O.write_spec p.test).2 (fun h => p.test.support h he rfl)

lemma self (w : Shape I) (p : Label D I) (he : p.i = p.j) :
    (L.box O w).ker p = (L.box O w).axis p.i (∫ d, p.f d ∂lam) := by
  rw [box_axis,← O.depth _ p.test.continuous p.test.hasCompactSupport
    (fun h => p.test.support h he rfl) _ (O.write_spec p.test).1 (valid O p he)]
  change (L.test p.i p.j _).kerMark.val w = _
  have a := valid O p he
  rw [← he,L.test_self _ a]
  rfl

variable [SecondCountableTopology K] {p : Label D I} {F : Light K}

lemma edge_value_ray {r : Ray K}
    (e : O.Renders p.f r.val) (h : p.i = p.j → r.val.Away) :
    (L.edge O p).kerMark = (L.act p.i p.j r).kerMark := by
  apply L.ker_congr (by simpa using valid O p) h
  rw [Light.ray_val]
  intro z hz
  exact ((O.write_spec p.test).1 ⟨z,hz⟩).trans (e _).symm

lemma edge_value
    (e : O.Renders p.f F) (h : p.i = p.j → F.Away) :
    (L.edge O p).kerMark = (L.test p.i p.j F).kerMark :=
  L.edge_value_ray O (by simpa) (by simpa)

lemma edge_mono (p q : Label D I) (hi : p.i = q.i) (hj : p.j = q.j) (h : p.f ≤ q.f) :
    (L.edge O p).kerMark ≤ (L.edge O q).kerMark := by
  have pq := valid O p
  rw [hi,hj] at pq
  unfold edge
  rw [hi,hj]
  apply L.ker_le (by simpa) (by simpa using valid O q)
  simpa using O.compare (O.write_spec p.test).1 (O.write_spec q.test).1 h

lemma edge_zero (p : Label D I) (hf : p.f = 0) :
    (L.edge O p).kerMark = (1 : L.B.Action).kerMark :=
  (L.edge_value O (by rw [hf]; exact fun z => rfl) (fun _ => Light.away_zero)).trans
    (L.test_zero ..)

lemma edge_rev (p : Label D I) :
    (L.edge O p.rev).kerMark = (L.edge O p).kerMark := by
  refine (L.edge_value O ?_ ?_).trans (L.test_rev (valid O p)).symm
  · intro z
    rw [Light.back_apply]
    change scale (z⁻¹:S.D).val * O.write p.f (z⁻¹:S.D) = LocalLaw.scale _ * p.f _
    rw [(O.write_spec p.test).1,← O.scale_eq,map_inv]
  · exact fun h => (valid O p h.symm).back

lemma edge_add (i j) (f g : D → ℝ) (hf hg hs) :
    (L.edge O ⟨i,j,f+g,hs⟩).kerMark =
      (L.edge O ⟨i,j,f,hf⟩ * L.edge O ⟨i,j,g,hg⟩).kerMark := by
  have a := valid O ⟨i,j,f,hf⟩
  have b := valid O ⟨i,j,g,hg⟩
  refine (L.edge_value O (p := ⟨_,_,_,hs⟩) ?_ (fun h => (a h).add (b h))).trans (L.test_add a b)
  intro z
  exact congrArg₂ (·+·) ((O.write_spec hf).1 z) ((O.write_spec hg).1 z)

lemma edge_pow_val
    (e : O.Renders p.f F) (h : p.i = p.j → F.Away) (n : ℕ) :
    (L.edge O p ^ n).kerMark = (L.test p.i p.j F ^ n).kerMark := by
  rw [edge,← L.test_nsmul (valid O p), ← L.test_nsmul h]
  apply L.ker_congr (fun he => by simpa using (valid O p he).nsmul n)
    (fun he => by simpa using (h he).nsmul n)
  rw [Light.ray_val,Light.ray_val]
  intro z hz
  rw [Light.nsmul_apply,Light.nsmul_apply]
  exact congrArg _ (((O.write_spec p.test).1 ⟨z,hz⟩).trans (e _).symm)

lemma edge_triangle (hL : Illuminated L)
    (p q r : Label D I) (hi : p.i = r.i) (hj : p.j = q.i) (hk : q.j = r.j)
    (h : ∀ a ∈ tsupport p.f, ∀ b ∈ tsupport q.f,
      p.f a < r.f (a*b) ∧ q.f b < LocalLaw.scale a * r.f (a*b))
    (n : ℕ) (w : Shape I) :
    (⨅ l : Fin (n+1), (L.edge O p ^ l.val * L.edge O q ^ (n-l.val)).ker w) ≤
      (L.edge O r ^ (n+1)).ker w := by
  obtain ⟨P,Q,e,a,d,b,c⟩ := O.extend_corner p.test q.test (O.write_spec r.test).1 h
  have a' (he : p.i = p.j) : P.Away := a (fun ha => p.test.support ha he rfl)
  have b' (he : q.i = q.j) : Q.Away := b (fun ha => q.test.support ha he rfl)
  refine le_trans ?_ (L.corner_test hL (j := q.i)
    (fun e => a' (hi.trans (e.trans hj.symm))) (fun e => b' (e.trans hk.symm)) (valid O r) c w)
  rw [← hi, ← hk]
  apply iInf_mono
  intro l
  exact Action.ker_mul (U := L.test p.i q.i P ^ l.val) (S := L.test q.i q.j Q ^ (n-l.val))
    (by rw [← hj]; exact (L.edge_pow_val O e a' _).le)
    (L.edge_pow_val O d b' _).le
    ((L.tests_commute ..).pow_pow ..) ((L.tests_commute ..).pow_pow ..) w

lemma comparison (hL : Illuminated L) (w : Shape I) (s) :
    (L.box O w).Comparison ((L.box O w).cube.cut s) := by
  have x : L.B.Down ((L.B.b w).cube.cut s) := ⟨s,rfl⟩
  exact
    { mono := fun p q i j h => (Action.refines_iff ..).mpr (L.edge_mono O p q i j h) x
      zero := fun p h => Action.pre_eq (L.edge_zero O p h) x
      rev := fun p => Action.pre_eq (L.edge_rev O p) x
      add := fun i j f g a b h => Action.pre_eq (L.edge_add O i j f g a b h) x
      triangle := by
        intro p q r i j k h n
        have a := Action.compare _ _ (L.edge_triangle O hL p q r i j k h n) x
        simp only [Action.mul_act,Action.pow_act] at a
        exact a }

lemma size {s : Set D} {r C m} (hr : Outlet.Reach s r C)
    (ne : p.i ≠ p.j) (hs : tsupport p.f ⊆ s) (hm : ∀ z, p.f z ≤ m) (w : Shape I) :
    (L.box O w).Size p r (C*m) := by
  have h (u : Shape I) (hw : C*m + u p.j / r ≤ u p.i) :
      rk ((L.edge O p).ker u) = u.vol / u p.i * ∫ d, p.f d ∂vol := by
    obtain ⟨F,e,c⟩ := O.covered hr p.test hs hm (u.pos _).le hw
    change rk ((L.edge O p).kerMark.val u) = _
    rw [L.edge_value O e (fun h => (ne h).elim),Action.kerMark_val,
      L.test_rank ne u c, S.cost_ne ne, O.toll _ p.test.continuous p.test.hasCompactSupport _ e]
  have nn := (p.test.nonneg 1).trans (hm 1)
  exact
    { rk_ker := by
        intro hw; change rk ((L.edge O p).ker w) = rk (⊤ : (L.B.b w).L) / _ * _
        rw [Frame.rk_top]; exact h w hw
      shape := Action.shape ne hr.pos (mul_nonneg hr.cost.le nn) h w }

lemma short (p q : Label D I) (ne : p.i ≠ p.j) (hi : p.i = q.i) (hj : p.j = q.j)
    {G Y : Light K}
    (e : O.Renders p.f F) (d : O.Renders q.f G) (ha : Y.Away) (h : F.Clears G Y)
    {c} (hc : 0 < c) (hd : c ≤ S.depth Y) (w : Shape I) :
    (L.box O w).ker p ⊓ (L.box O w).axis p.j c ≤ (L.box O w).ker q := by
  rw [box_axis]
  change (L.edge O p).kerMark.val w ⊓ _ ≤ (L.edge O q).kerMark.val w
  rw [L.edge_value O e (fun h => (ne h).elim),
    L.edge_value O d (fun h => (ne (hi.trans (h.trans hj.symm))).elim),← hi,← hj]
  exact L.shorter (p := F.ray) (q := G.ray) ne Y ha (by simpa) hc hd w

end Lab

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
