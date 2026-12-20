module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.EchoGlue
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.SproutBase
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.TubeLocal

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

variable {X S D : Scheme.{0}} {k : Type} [Field k]


private lemma frame_induction [AlgebraicGeometry.IsNoetherian X] [X.IsSeparated]
    (L : X.Line) (P : X.Opens → Prop)
    (atom : ∀ U, IsAffineOpen U → ∀ u : X.Rawˣ, L.RegOn U (u : X.Raw) → P U)
    (glue : ∀ U V, P U → P V → P (U ⊓ V) → P (U ⊔ V)) : P ⊤ := by
  suffices ∀ U, P U → (∀ W, IsAffineOpen W → P (U ⊓ W)) → P ⊤ by
    have p := atom ⊥ (isAffineOpen_bot X) 1 (by intro _ h; cases h)
    exact this ⊥ p (fun _ _ => by simpa)
  intro U
  induction U using (wellFounded_gt (α := X.Opens)).induction with
  | h U ih =>
    intro h k
    by_cases hx : ∀ x, x ∈ U
    · rwa [← top_unique (fun x _ => hx x)]
    obtain ⟨x,hx⟩ := not_forall.mp hx
    obtain ⟨u,hu⟩ := L.exists_frame' x
    obtain ⟨t,ht,ot,xt⟩ := mem_nhds_iff.mp hu.eventually
    obtain ⟨V,av,xv,hv⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨t,ot⟩) xt
    refine ih (U ⊔ V) (show U < U ⊔ V from lt_of_le_not_ge le_sup_left (fun l => hx (l (Or.inr xv))))
      (glue _ _ h (atom _ av u (fun _ hy => ht (hv hy))) (k V av))
      (fun W aw => ?_)
    rw [inf_sup_right]
    refine glue _ _ (k _ aw) (atom _ (av.inf aw) u (fun _ hy => ht (hv hy.1))) ?_
    rw [inf_assoc]
    exact k _ (aw.inf (av.inf aw))

lemma iso_frame {L : X.Line} (u : X.Rawˣ) (h : L.Reg (u : X.Raw)) : L.Isomorphic 1 := by
  refine LineBundle.Isomorphic.symm ⟨u, ?_⟩
  rw [mul_one]
  exact LineBundle.ext_unit (fun x => ⟨_,LineBundle.reg_principal _ _ x,h x,u.isUnit.apply x⟩)

lemma open_square {Y Z : Scheme} {f : Y ⟶ X} {U : X.Opens} {j : Z ⟶ Y}
    [IsOpenImmersion j] (r : Set.range j = (f ⁻¹ᵁ U : Set Y)) :
    ∃ g, IsPullback j g f U.ι := by
  refine ⟨_,(IsOpenImmersion.isPullback _ _ _ _
    (IsOpenImmersion.lift_fac _ _ ?_).symm ?_).flip⟩
  · rw [U.range_ι]
    rintro _ ⟨z,rfl⟩
    exact r.le ⟨z,rfl⟩
  · rw [U.opensRange_ι]
    exact SetLike.coe_injective r.symm

/-- Uniformly over base change and sufficiently deep dilations,
restriction to the boundary induces an isomorphism on cohomology
with support in V(p) on the preimage of U. -/
def Tuned (k : Type) [Field k] (L : X.Line) (x : X.Raw) (s : X ⟶ S)
    (p : S.Raw) (N : ℕ) (U : X.Opens) :=
  ∀ {T Y E : Scheme} [IsLocallyNoetherian T] {r : T ⟶ S} {δ : Gauge T}
    {f : Y ⟶ X} [IsAffineHom f] {b : Y ⟶ T} [LocallyOfFiniteType b] {y : Y.Raw}
    {i : E ⟶ Y} {n : ℕ},
    (n : k) ≠ 0 → δ.L.Isomorphic 1 → r.rawMap p ^ N ∣ δ.t →
    (∀ z, IsRegular (b.rawMap (r.rawMap p) z)) →
    Sprout L x s r δ f b y → i.IsHypersurface y →
    Echo.On n i (b ⁻¹' (T.unitOpen (r.rawMap p) : Set T)ᶜ) (f ⁻¹ᵁ U)

variable {L : X.Line} {x : X.Raw} {s : X ⟶ S} {p : S.Raw}

lemma Tuned.sup {U V : X.Opens} {N} (hu : Tuned k L x s p N U)
    (hv : Tuned k L x s p N V) (hw : Tuned k L x s p N (U ⊓ V)) :
    Tuned k L x s p N (U ⊔ V) := by
  intro T Y E _ r δ f _ b _ y i n hn hd hN reg sp hi
  rw [Scheme.Hom.preimage_sup]
  exact Echo.On.sup ((T.unitOpen _).isOpen.isClosed_compl.preimage b.continuous)
    (hu hn hd hN reg sp hi) (hv hn hd hN reg sp hi)
    (by rw [← Scheme.Hom.preimage_inf]; exact hw hn hd hN reg sp hi)

lemma deep [EtHomotopy] [IsAlgClosed k] (m : S ⟶ Sp k)
    [IsAffine S] [IsLocallyNoetherian S] [IsSFT s]
    (hp : (1 : S.Line).Reg p)
    {d : D ⟶ X} (hd : d.IsHypersurface x)
    (sm : ∀ z, IsUnit (p ((d ≫ s) z)) → (d ≫ s).SmoothAt z) :
    ∀ᶠ N in Filter.atTop, Tuned k L x s p N ⊤ := by
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have := QuasiCompact.compactSpace_of_compactSpace s
  have : AlgebraicGeometry.IsNoetherian X := {}
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from s]; infer_instance⟩
  refine frame_induction L (fun U => ∀ᶠ N in Filter.atTop, Tuned k L x s p N U) ?_ ?_
  · intro U aff u hu
    have : IsAffine (U : Scheme) := aff
    have := hd.closed
    have sq := IsPullback.of_hasPullback d U.ι
    have := IsAffine.of_isPullback sq.flip
    have lift := lifts (pullback.snd d U.ι ≫ U.ι ≫ s)
      (fun x => S.regAt_𝒪.mp (hp x)) (by
        rw [← Category.assoc, ← sq.w, Category.assoc]
        exact fun z hz => ((pullback.fst d U.ι).smoothAt _).comp (sm _ hz))
    filter_upwards [lift, Filter.eventually_gt_atTop 0] with N hN pos
    intro T Y E _ r δ f _ b _ y i n hn hδ dvd reg sp hi Z A j _ e a range pb
    obtain ⟨g,t⟩ := open_square range
    have := IsAffine.of_isPullback t.flip
    rw [← pre_comp]
    refine Tube.echo (r ≫ m) hn (hp.pull r) (hi.pull pb)
      ((sp.xbc t).tube ?_ hδ hp ?_ (hd.pull sq) pos hN dvd)
    · exact iso_frame (Units.map U.ι.rawMap.toMonoidHom u)
        (fun z => hu.pull U.ι z.2)
    · rw [raw_comp]; exact j.regular_rawMap_of_flat reg
  · intro U V h g w
    filter_upwards [h,g,w] with _ a b c using a.sup b c

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
