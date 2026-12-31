module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Windup

/-!
# Uniform error tends to zero; orientations together give exchange
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Filter _root_.Topology

theorem Term.charge_zero {ι : Type*} (q : Term ι) : q.charge (fun _ => 0) = 0 := by
  induction q <;> simp [charge, *]

theorem tag_tendsto {P : Type*} [AddCommGroup P] [Fuel P]
    (t : Weight) (x y z : ℕ) (q : Term (Box P)) :
    Tendsto (priceTag t x y z q) (𝓝[>] 0) (𝓝 0) := by
  have c : Continuous (priceTag t x y z q) :=
    continuous_const.mul (q.charge_cont (fun B => err_cont ..))
  simpa only [priceTag, err_zero, q.charge_zero, mul_zero] using
    (c.tendsto 0).mono_left (show 𝓝[>] (0:ℝ) ≤ _ from nhdsWithin_le_nhds)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]

abbrev proposal (W : Box (Pole K) → L) (x y : ℕ) (p : Seam K)
    (q : Term (Box (Pole K))) (A C : Pole K) :=
  rk (q.eval (fun B => soak W x y p (boost B x y A C)))

abbrev Funded (A : Pole K) (r : ℝ) : Prop := Minted A ∧ mass A = r

namespace Price

variable [Fine K] [HaveEdgeGeometry]
  {R : Rates K} [R.Valid] {t : Weight} {W : Box (Pole K) → L}
  {p : Seam K} {x y : ℕ}
  (w : Price (coin R) t W) (ne : x ≠ y) (hs : Hush R p) (hp : 0 < p)
  {q : Term (Box (Pole K))} (l : ∀ B ∈ q.vars, Large t x y p B)

include w ne hs hp l

/-- Uniform in A,C. D prescribes the fixed y penalty. -/
theorem estimate {ε : ℝ} (pos : 0 < ε) :
    ∃ D : Pole K, Funded D p.flip.mass ∧
      ∀ A C, Funded A p.mass → mass C = p.flip.mass →
        |proposal W x y p q A C - rk (q.eval (fun B => W (cut B y (D-C))))| ≤ ε := by
  obtain ⟨z,d,pz,v⟩ := freshZ t q ne
  have a : 0 < p.mass / 3 := div_pos (Seam.mass_pos hp) (by norm_num)
  have b := Seam.mass_pos (pos_flip hp)
  obtain ⟨e,le,he,lt⟩ := (((tag_tendsto t x y z q).eventually (ge_mem_nhds pos)).and
    (Ioo_mem_nhdsGT (lt_min a b))).exists
  obtain ⟨pa,pb⟩ := lt_min_iff.mp lt
  have g : Margin p e := ⟨hp.le,he,by linarith,pb⟩
  obtain ⟨D,md,wd,u,pu,spot⟩ := g.spot
  refine ⟨D, ⟨md,wd⟩, fun A C fa wc => ?_⟩
  let := q.finite.fintype
  have ny (B : q.vars) : 0 ≤ (t.atBox B.val).w y := by
    linarith [(l B.val B.property).2]
  obtain ⟨m,mu,S,F,sale,r⟩ := g.market R fa.1 fa.2 pu ny
  have booth : Booth R t W x y z p e m A S F := ⟨sale,d,w,hs⟩
  obtain ⟨_,_,c⟩ := token booth.ap.le wd (spot m sale.disc.pos.le mu)
  exact (booth.flatten c q pz.le wc (fun B h => ⟨v B h,l B h,r ⟨B,h⟩⟩)).trans le

variable {A C D : Pole K}

theorem invariant (fa : Funded A p.mass) (fd : Funded D p.mass)
    (wc : mass C = p.flip.mass) :
    proposal W x y p q A C = proposal W x y p q D C := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_forall_pos_le_add (fun ε pos => ?_)
  obtain ⟨_,_,h⟩ := w.estimate ne hs hp l (half_pos pos)
  have i := h A C fa wc
  have j := h D C fd wc
  rw [abs_sub_le_iff] at i j ⊢
  constructor <;> linarith

theorem proposal_eq (fa : Funded A p.mass) (fc : Funded C p.flip.mass) :
    proposal W x y p q A C = rk (q.eval W) := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_forall_pos_le_add (fun ε pos => ?_)
  obtain ⟨D,fd,h⟩ := w.estimate ne hs hp l pos
  have l' B (hb : B ∈ q.vars) : Large t y x p.flip B := by
    simpa [Large] using (l B hb).symm
  have flip T : proposal W x y p q A T = proposal W y x p.flip q T A := by
    simp only [proposal, soak_flip W x y, boost_swap _ x y]
  rw [zero_add,flip,w.invariant ne.symm hs.flip (pos_flip hp) l' fc fd
    (by rw [p.flip_flip,fa.2]), ← flip]
  simpa only [sub_self,cut_zero] using h A D fa fd.2

end Price
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
