module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Deep
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveGeometry

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

variable {k : Type} [Field k]

namespace Base

variable (B : Base k)


instance : B.S.IsSeparated := ⟨by rw [← terminal.comp_from B.β]; infer_instance⟩

lemma finite_compl {V : B.S.Opens} (h : (V : Set B.S).Nonempty) :
    (V : Set B.S)ᶜ.Finite :=
  have := LocallyOfFiniteType.jacobsonSpace B.β
  (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve (by rw [Scheme.topologicalKrullDim_eq, B.dim])
    V.isOpen.isClosed_compl (by simpa using h.ne_empty)).1

lemma frame {S : Set B.S} (hf : S.Finite) {U : B.S.Opens} (h : S ⊆ U) (L : B.S.Line) :
    ∃ V : B.S.Opens, IsAffineOpen V ∧ S ⊆ V ∧ V ≤ U ∧ (V.ι.lineMap L).Isomorphic 1 := by
  obtain ⟨M,hM⟩ := ((isProjective_iff_exists_isAmple _).mp B.projective).2
  obtain ⟨n, ⟨s,rs,a,hs,le⟩, t,rt,b,ht,_⟩ := ((hM.eventually_avoid hf h).and
    (hM.eventually_avoid_finset L (U := U)
      (fun _ hx => h (hf.mem_toFinset.mp hx)))).exists
  let V := B.S.unitOpen s ⊓ B.S.unitOpen t
  refine ⟨V,a.inf b, fun _ hx => ⟨hs hx,ht _ (hf.mem_toFinset.mpr hx)⟩, inf_le_left.trans le, ?_⟩
  have us : IsUnit (V.ι.rawMap s) :=
    Pi.isUnit_iff.mpr fun z => (rs.mem_unitOpen.mp z.prop.1).map (V.ι.mapOs z)
  have ut : IsUnit (V.ι.rawMap t) :=
    Pi.isUnit_iff.mpr fun z => (rt.mem_unitOpen.mp z.prop.2).map (V.ι.mapOs z)
  have := (iso_frame us.unit (rs.pull _)).inv.mul (iso_frame ut.unit (rt.pull _))
  rwa [map_mul, inv_mul_cancel_left, inv_one, one_mul] at this

end Base

namespace Gauge

variable {S T : Scheme.{0}}

lemma pull_pow (g : Gauge S) (f : T ⟶ S) (n : ℕ) : (g ^ n).pull f = g.pull f ^ n := by
  induction n <;> simp_all [pow_succ,pull_mul]

lemma regular [IsIntegral S] (g : Gauge S) (h : (g.good : Set S).Nonempty)
    (s : S) : IsRegular (g.t s) := by
  obtain ⟨z,hz⟩ := h; exact g.reg.isRegular (fun e => ((g.mem_good _).mp hz).ne_zero (congrFun e z)) s

end Gauge

variable {X S D : Scheme.{0}} {L : X.Line} {x : X.Raw}

/-- Outcome for exact powers of the gauge. -/
private def EvenDepth (k : Type) [Field k] (L : X.Line) (x : X.Raw) (s : X ⟶ S)
    (g : Gauge S) (N : ℕ) :=
  ∀ {T Y E : Scheme} [IsLocallyNoetherian T] {r : T ⟶ S} {δ : Gauge T}
    {f : Y ⟶ X} [IsAffineHom f] {b : Y ⟶ T} [LocallyOfFiniteType b] [Flat b]
    {y : Y.Raw} {i : E ⟶ Y} {n : ℕ},
    (n : k) ≠ 0 → δ = g.pull r ^ N → (∀ z, IsRegular (δ.t z)) →
    Sprout L x s r δ f b y → i.IsHypersurface y →
    Echo n i (b ⁻¹' (δ.good : Set T)ᶜ)

private lemma even [EtHomotopy] [IsAlgClosed k] (m : S ⟶ Sp k)
    [IsAffine S] [IsLocallyNoetherian S] {s : X ⟶ S} [IsSFT s]
    {g : Gauge S} (hg : g.L.Isomorphic 1)
    {d : D ⟶ X} (hd : d.IsHypersurface x)
    (sm : ∀ z, (d ≫ s) z ∈ g.good → (d ≫ s).SmoothAt z) :
    ∀ᶠ N in Filter.atTop, EvenDepth k L x s g N := by
  obtain ⟨u,hu⟩ := Sprout.frame hg
  let p := g.t * (u⁻¹).val
  have hp : (1 : S.Line).Reg p := by simpa using g.reg.mul hu.inv
  have e (z) : IsUnit (p z) ↔ z ∈ g.good := by
    rw [g.mem_good]; exact IsUnit.mul_iff.trans (and_iff_left (u⁻¹.isUnit.apply z))
  have openEq : S.unitOpen p = g.good := by ext; exact hp.mem_unitOpen.trans (e _)
  filter_upwards [deep (L := L) m hp hd (fun z hz => sm z ((e _).mp hz)),
    Filter.eventually_gt_atTop 0] with N h pos
  intro T Y E _ r δ f _ b _ _ y i n hn eq reg sp hi
  subst δ
  have dvd : r.rawMap p ^ N ∣ (g.pull r ^ N).t := by
    rw [Gauge.pow_t,Gauge.pull_t]
    apply pow_dvd_pow_of_dvd
    exact map_dvd _ ⟨u,by rw [show p = _ from rfl,mul_assoc,Units.inv_mul,mul_one]⟩
  have ht : Echo.On n i (b ⁻¹' (T.unitOpen (r.rawMap p) : Set T)ᶜ) (f ⁻¹ᵁ ⊤) := h hn (by simpa using (hg.pull r).pow N) dvd
    (b.regular_rawMap_of_flat (fun z => by
      obtain ⟨v,hv⟩ := (dvd_pow_self _ pos.ne').trans dvd
      rw [hv] at reg; exact (reg z).of_mul_left)) sp hi
  rw [Scheme.Hom.preimage_top, ← hp.preimage_unitOpen,openEq] at ht
  rw [Gauge.good_pow _ _ pos.ne',Gauge.pull_good]
  exact ht.echo

variable {B : Base k}

/-- Outcome allowing clipping. The actual gauge may differ at the
distinguished point, which we want to keep even if the original family
is bad there. -/
def Deep (L : X.Line) (x : X.Raw) (s : X ⟶ B.S) (g : Gauge B.S) (N : ℕ) :=
  ∀ (C : Base k) {Y E : Scheme} {r : C.S ⟶ B.S} {δ : Gauge C.S}
    {f : Y ⟶ X} [IsAffineHom f] {b : Y ⟶ C.S} [LocallyOfFiniteType b] [Flat b]
    {y : Y.Raw} {i : E ⟶ Y} {n : ℕ},
    (n : k) ≠ 0 → (δ.good : Set C.S).Nonempty →
    (∃ V : C.S.Opens, (δ.good : Set C.S)ᶜ ⊆ V ∧
      δ.pull V.ι = g.pull (V.ι ≫ r) ^ N) →
    Sprout L x s r δ f b y → i.IsHypersurface y →
    Echo n i (b ⁻¹' (δ.good : Set C.S)ᶜ)

lemma eventually_deep [EtHomotopy] [IsAlgClosed k]
    {s : X ⟶ B.S} [IsSFT s]
    {g : Gauge B.S} (hg : (g.good : Set B.S).Nonempty)
    {d : D ⟶ X} (hd : d.IsHypersurface x)
    (sm : ∀ z, (d ≫ s) z ∈ g.good → (d ≫ s).SmoothAt z) :
    ∀ᶠ N in Filter.atTop, Deep L x s g N := by
  obtain ⟨U,aff,cov,_,hu⟩ := B.frame (B.finite_compl hg) (U := ⊤) (fun _ _ => trivial) g.L
  have : IsAffine (U : Scheme) := aff
  have sq := IsPullback.of_hasPullback s U.ι
  have sqD := IsPullback.of_hasPullback d (pullback.fst s U.ι)
  have sq' := sqD.paste_vert sq
  have ev := even (L := (pullback.fst s U.ι).lineMap L) (U.ι ≫ B.β)
    (s := pullback.snd s U.ι) (g := g.pull U.ι) hu (hd.pull sqD)
    (fun z hz => (sm _ (by rw [← Scheme.Hom.comp_apply,sq'.w];
                            rw [Gauge.pull_good] at hz; exact hz)).baseChange sq')
  filter_upwards [ev,Filter.eventually_gt_atTop 0] with N depth pos
  rintro C Y E r δ f _ b _ _ y i n hn ne ⟨V,v,e⟩ sp hi
  have eq : V.ι ⁻¹ᵁ δ.good = (V.ι ≫ r) ⁻¹ᵁ g.good := by
    rw [← Gauge.pull_good,e,Gauge.good_pow _ _ pos.ne',Gauge.pull_good]
  have sv : (δ.good : Set C.S)ᶜ ⊆ ((V ⊓ r ⁻¹ᵁ U : C.S.Opens) : Set C.S) := by
    intro z hz
    exact ⟨v hz,cov (fun h => hz (show (⟨z,v hz⟩ : V) ∈ V.ι ⁻¹ᵁ δ.good from by rw [eq]; exact h))⟩
  obtain ⟨W,aw,cw,l,_⟩ := C.frame (C.finite_compl ne) sv 1
  have : IsAffine (W : Scheme) := aw
  have : IsAffineHom W.ι := IsAffineHom.of_comp _ C.β
  obtain ⟨r',w⟩ : ∃ r', r' ≫ U.ι = W.ι ≫ r := by
    refine ⟨_, IsOpenImmersion.lift_fac _ _ ?_⟩
    rw [U.range_ι]
    rintro _ ⟨z,rfl⟩; exact (l z.2).2
  have pb := IsPullback.of_hasPullback b W.ι
  obtain ⟨F,ef,sp'⟩ := (sp.tbc pb).rebase sq w
  have : IsAffineHom (F ≫ pullback.fst s U.ι) := by
    have := MorphismProperty.of_isPullback (P := @IsAffineHom) pb.flip inferInstance
    rw [ef]; infer_instance
  have := IsAffineHom.of_comp F (pullback.fst s U.ι)
  have w' : δ.pull W.ι = (g.pull U.ι).pull r' ^ N := by
    rw [← Gauge.pull_comp,w, ← C.S.homOfLE_ι (l.trans inf_le_left),
      Gauge.pull_comp,e,Gauge.pull_pow,Category.assoc, ← Gauge.pull_comp]
  have ep := IsPullback.of_hasPullback i (pullback.fst b W.ι)
  rw [Echo.open_iff ep (δ.good.isOpen.isClosed_compl.preimage b.continuous)
    (by rw [Echo.pb_range pb,W.range_ι]; exact Set.preimage_mono cw),
    ← pre_comp,pb.w,pre_comp, Set.preimage_compl,
    ← Scheme.Hom.coe_preimage, ← Gauge.pull_good]
  exact depth hn w' (W.ι.regular_rawMap_of_flat (δ.regular ne)) sp' (hi.pull ep)

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
