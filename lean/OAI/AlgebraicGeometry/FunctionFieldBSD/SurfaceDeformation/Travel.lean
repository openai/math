module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.TravelEval
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Embark
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Fair

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation.Family

open SurfaceTate OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces Scheme.Hom

variable {k : Type} [Field k] {d : ℕ} {B : Base k}
  {M : Family B.S d} {A S : Panel k d}

private lemma aff (b : Dock B M S) {U : B.S.Opens} (h : b.o.point ∈ U) (fair : M.Fair U) :
    OneAffine (P := M.F.pair) B.β U M.s := by
  obtain ⟨σ,e⟩ := b.o.lift_open h
  let V := S.X.unitOpen S.F.x
  refine ⟨σ, by rw [← Category.assoc,e,b.o.eq],
    S.X,b.i,S.π,by rw [e]; exact b.pb, V, ?_, ?_, ?_⟩
  · change _ = b.i ⁻¹' M.F.pair.boundaryᶜ
    rw [Set.preimage_compl,boundary_pre b.painted.x]
    ext x
    exact S.F.reg_x.mem_unitOpen.trans (not_not.symm.trans (S.F.boundary_iff x).not.symm)
  · exact S.surface.ample.isAffineOpen S.π (by rw [← S.surface.hx_eq]; exact S.F.reg_x)
  · obtain ⟨sm,rd⟩ := smoothOfRelativeDimension_iff_rdim.mp
      (fair.surface.bc b.pb (fun x => by rwa [b.o.apply]))
    rw [smoothOfRelativeDimension_iff_rdim]
    exact ⟨inferInstance, fun x => by rw [rdim_comp,rdim_of_etale,rd,zero_add]⟩

private lemma gauge [Smooth S.π] [Smooth (S.ι 1 ≫ S.π)]
    (a : Dock B M A) (b : Dock B M S) (ne : a.o.point ≠ b.o.point) :
    ∃ g : Gauge B.S, M.ink ∣ g ∧ b.o.point ∈ g.good ∧ M.Fair g.good ∧
      Set.range a.o.o ⊆ (g.good : Set B.S)ᶜ := by
  obtain ⟨V,h,fair⟩ := b.fair
  let W : B.S.Opens := ⟨_, a.o.o.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨L,hL⟩ := ((isProjective_iff_exists_isAmple _).mp B.projective).2
  have hw : b.o.point ∈ V ⊓ W := ⟨h, by rintro ⟨x,hx⟩; rw [a.o.apply] at hx; exact ne hx⟩
  obtain ⟨_,_,_,reg,bv,_,le⟩ := hL.exists_unitOpen_le hw
  obtain ⟨g,_,_,_,e⟩ := Gauge.of_reg reg
  rw [← e] at bv le
  refine ⟨M.ink * g,dvd_mul_right .., ?_⟩
  rw [Gauge.good_mul]
  exact ⟨⟨b.good,bv⟩, fair.mono (inf_le_right.trans (le.trans inf_le_left)),
    fun _ hx hz => (le hz.2).2 hx⟩

/-- Outcome at one coefficient level. -/
def PassageResult (A : Panel k d) (R : S.Path) (cost n : ℕ) :=
  ∃ (L : Dilation k d) (T : L.Travel A R cost),
    Function.Surjective ((BFlag.mapPair T.φ.flag_fiber).pull (ZMod n) 2)

private lemma finish [IsAlgClosed k] [EtIntegralBC.{0}]
    (a : Dock B M A) (q : B.Place) (R : Route M S (𝟙 _) q)
    {U : B.S.Opens} (h : q.point ∈ U)
    (c : Passage U a.o) {n}
    (trans : c.Extends (P := M.F.pair) M.s n)
    {δ : Gauge c.C.S} (good : δ.good = c.W)
    {cost : ℕ} (bound : δ.L.degree c.C.β ≤ (cost : ℤ) * c.e)
    (L : Hull M c.C c.r δ)
    (e : Echo n (L.F.ι 1) (L.π ⁻¹' (δ.good : Set c.C.S)ᶜ)) :
    PassageResult A R.R cost n := by
  obtain ⟨V,_⟩ := a.route c.r c.point c.point_r (U := ⊤) trivial
  obtain ⟨φ,hφ⟩ := L.eval c.point (good.symm ▸ c.point_mem) V (𝟙 _)
    (Category.id_comp _) (Category.comp_id _) (Category.id_comp _) (etaleAt ..)
  obtain ⟨s,inj,w⟩ := c.over q h
  choose σ hσ using fun j => L.eval (s j) (good.symm ▸ (w j).2.2) R c.r
    (Category.comp_id _) (w j).1 rfl (w j).2.1
  refine ⟨L.dilation, ⟨V.R,φ,c.e,c.pos,σ, ?_, bound⟩,
    L.embark good e trans φ.fiber (hφ ▸ φ.square) φ.flag_fiber⟩
  intro i j hij
  exact inj (by dsimp only [Dilation.Eval.point] at hij; rwa [hσ,hσ] at hij)

/-- Travel over a suitable compact base curve, with bounded cost.
The path for S and the bound do not depend on the coefficient exponent. -/
lemma travel [IsAlgClosed k] [FFAlg k] [EtIntegralBC.{0}] [EtHomotopy] [Transport]
    [Smooth S.π] [Smooth (S.ι 1 ≫ S.π)]
    (a : Dock B M A) (b : Dock B M S) (ne : a.o.point ≠ b.o.point)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    ∃ (R : S.Path) (cost : ℕ), SmoothOfRelativeDimension 2 R.π ∧
      ∀ t : ℕ, PassageResult A R cost (ℓ ^ t) := by
  obtain ⟨g,dvd,good,fair,bad⟩ := gauge a b ne
  have gne : (g.good : Set B.S).Nonempty := ⟨_,good⟩
  obtain ⟨N,deep,pos⟩ := ((eventually_deep (L := M.F.H) (s := M.s) gne (hyp M.F)
    (fun z hz => (fair.curve z hz).1)).and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨R,hr⟩ := b.route (𝟙 _) b.o (Category.comp_id _) good
  refine ⟨R.R, ((g ^ N).L.degree B.β).toNat, fair.surface.bc R.pb hr, fun t => ?_⟩
  have := fair.surface.restrict
  have : Smooth ((M.F.ι 1 ≫ M.s) ∣_ g.good) := fair.curve.restrict
  obtain ⟨c,trans⟩ : ∃ c : Passage g.good a.o, c.Extends (P := M.F.pair) M.s (ℓ ^ t) :=
    Transport.lift (P := M.F.pair) _ _ _ a.o.eq bad M.s (M.F.ι 1) rfl (aff b good fair) hℓ t
  obtain ⟨δ,hδ,w,bound,V,v,e⟩ := c.clip bad gne (g ^ N) (g.good_pow N pos.ne') M.ink
    (dvd.trans (dvd_pow_self g pos.ne')) a.good
  rw [Gauge.pull_pow] at e
  have hne : (δ.good : Set c.C.S).Nonempty := by rw [w]; exact ⟨_,c.point_mem⟩
  have := c.flat
  have := c.finite
  obtain ⟨L⟩ := hull_exists (M := M) hδ hne
  refine finish a b.o R good c trans w
    (bound.trans (mul_le_mul_of_nonneg_right (Int.self_le_toNat _) (by positivity))) L ?_
  exact deep c.C (by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ) hne
    ⟨V,v,e⟩ L.sp (hyp L.F)

end Deformation.Family
end OAI.AlgebraicGeometry.FunctionFieldBSD
