module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.SproutBase
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Principal
public import OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace.Existence
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

variable {X S T Y D A : Scheme.{0}}


private lemma regular_extend {L M : X.Line} {d y} (hd : L.Reg d) (hy : M.Reg y)
    (good : ∀ p, IsUnit (d p) → IsRegular (y p)) (x) (r : IsRegular (d x)) :
    IsRegular (y x) := by
  rw [← isLeftRegular_iff_isRegular, isLeftRegular_iff_right_eq_zero_of_mul]
  intro a e
  obtain ⟨b,hb,rfl⟩ := X.exists_regAt a
  obtain ⟨u,hu⟩ := L.exists_frame' x
  apply (hu.frame_iff'.mp (hd x)).eq_zero_of_eventually hb
  · exact ((u⁻¹.isUnit.apply x).isRegular.mul r).mem_nonZeroDivisors
  filter_upwards [Sheets.RegAt.eventuallyEq ((hy x).mul hb.line)
    (LineBundle.reg_zero _ x) e] with p hp h
  exact (good p (IsUnit.mul_iff.mp h).right).left (hp.trans (mul_zero _).symm)

private lemma flat_open (j : A ⟶ Y) [IsOpenImmersion j] (b : Y ⟶ T) [Flat (j ≫ b)]
    (p : A) : (b.mapOs (j p)).Flat := by
  have : ((j ≫ b).mapOs p).Flat := Flat.stalkMap ..
  rw [Scheme.Hom.comp_mapOs] at this
  exact (RingHom.Flat.respectsIso.cancel_right_isIso (b.stalkMap _) (j.stalkMap p)).mp this

private lemma good {L : X.Line} {x : X.Raw} {s : X ⟶ S} {r : T ⟶ S} {δ : Gauge T}
    {f : Y ⟶ X} {b : Y ⟶ T} {y : Y.Raw} [Flat s] [Flat r]
    (sp : Sprout L x s r δ f b y) (hx : L.Reg x) (rx : ∀ q, IsRegular (x q))
    (p) (hp : b p ∈ δ.good) : (b.mapOs p).Flat ∧ IsRegular (y p) := by
  have sq := (isPullback_morphismRestrict b δ.good).flip
  have cart := (sp.tbc sq).fiber hx ((δ.pull_eq_one _).mpr fun q => q.2)
  have := MorphismProperty.of_isPullback (P := @Flat) cart inferInstance
  have := MorphismProperty.of_isPullback (P := @Flat) cart.flip inferInstance
  have : Flat ((b ⁻¹ᵁ δ.good).ι ≫ b) := by rw [sq.w]; infer_instance
  refine ⟨flat_open (b ⁻¹ᵁ δ.good).ι b ⟨p,hp⟩, ?_⟩
  have hf : IsRegular (f.rawMap x p) := (flat_open (b ⁻¹ᵁ δ.good).ι f ⟨p,hp⟩).map_regular (rx _)
  rw [sp.eq,Pi.mul_apply] at hf
  exact hf.of_mul_right

private lemma regular_after {x d y : A.Raw} {i : D ⟶ A} {j : Y ⟶ A}
    (hi : i.IsHypersurface x) (hj : j.IsHypersurface (x - d * y))
    (rx : ∀ p, IsRegular (x p)) (rd : ∀ p, IsRegular (i.rawMap d p))
    (p) : IsRegular (j.rawMap d p) := by
  have := hj.closed
  have sat (q : A) (b) : x q ∣ d q * b → x q ∣ b := by
    by_cases h : IsUnit (x q)
    · exact fun _ => h.dvd
    obtain ⟨v,rfl⟩ := (hi.mem_range_iff _).mpr h
    rw [← hi.mapOs_zero_iff,← hi.mapOs_zero_iff,map_mul]
    exact isLeftRegular_iff_right_eq_zero_of_mul.mp (rd v).left _
  rw [← isLeftRegular_iff_isRegular, isLeftRegular_iff_right_eq_zero_of_mul]
  intro b
  obtain ⟨a,rfl⟩ := (show Function.Surjective (j.mapOs p) from
    SurjectiveOnStalks.stalkMap_surjective j p) b
  rw [Scheme.Hom.rawMap_apply, ← map_mul,hj.mapOs_zero_iff,hj.mapOs_zero_iff,
    Pi.sub_apply,Pi.mul_apply]
  generalize j p = q at *
  rintro ⟨e,h⟩
  obtain ⟨v,hv⟩ := sat q (a + y q * e) ⟨e, by rw [mul_add,h]; ring⟩
  have : e = d q * v := (rx q).left (by dsimp; linear_combination -h + d q * hv)
  exact ⟨v,by rw [this] at hv; linear_combination hv⟩

private lemma bad {x y : A.Raw} {a : A ⟶ T} {δ : Gauge T} {i : D ⟶ A} {j : Y ⟶ A}
    [IsLocallyNoetherian T] [IsLocallyNoetherian Y]
    (hi : i.IsHypersurface x) (hj : j.IsHypersurface (x - a.rawMap δ.t * y))
    [Flat (i ≫ a)] (rx : ∀ p, IsRegular (x p)) (rd : ∀ p, IsRegular (δ.t p))
    (p : Y) (hp : (j ≫ a) p ∉ δ.good) :
    ((j ≫ a).mapOs p).Flat := by
  have := hi.closed
  have := hj.closed
  obtain ⟨T',k,hk⟩ := δ.reg.exists_isHypersurface
  let g := pullback.fst (i ≫ a) k
  let b := pullback.snd (i ≫ a) k
  obtain ⟨c,hc⟩ := hj.lift (g ≫ i) (by
    rw [map_sub,map_mul,← raw_comp,Category.assoc,pullback.condition,raw_comp,raw_comp,
      hi.eq_zero,hk.eq_zero,map_zero,map_zero,zero_mul,sub_self])
  have sq : IsPullback c b (j ≫ a) k := by
    refine .mk' (by rw [← Category.assoc,hc,Category.assoc,pullback.condition]) ?_ ?_
    · intro Z u v h e
      exact pullback.hom_ext ((cancel_mono i).mp (by
        rw [Category.assoc,Category.assoc,← hc,← Category.assoc,h,Category.assoc])) e
    · intro Z u v h
      have := congrArg (u.rawMap ·) hj.eq_zero
      rw [← raw_comp,map_sub,map_mul,← raw_comp,Category.assoc,h,raw_comp (f := v),
        hk.eq_zero,map_zero,zero_mul,sub_zero,map_zero] at this
      obtain ⟨l,e⟩ := hi.lift _ this
      refine ⟨pullback.lift l v (by rw [← Category.assoc,e,Category.assoc,h]),
        (cancel_mono j).mp ?_, pullback.lift_snd ..⟩
      rw [Category.assoc,hc,pullback.lift_fst_assoc,e]
  obtain ⟨q,rfl⟩ := ((hk.pull sq.flip).mem_range_iff p).mpr (by
    rw [Scheme.Hom.rawMap_apply,isUnit_map_iff, ← δ.mem_good]; exact hp)
  apply flat_of_principal hk sq q
  rw [raw_comp]
  exact regular_after hi hj rx (by rw [← raw_comp]; exact (i ≫ a).regular_rawMap_of_flat rd) _

/-- Construct the dilation by the single equation x=δy in the total space
of a line bundle. -/
lemma sprout_exists {L : X.Line} {x : X.Raw} {i : D ⟶ X}
    (s : X ⟶ S) (r : T ⟶ S) (δ : Gauge T) [IsLocallyNoetherian T]
    [Flat s] [IsSFT s] [Flat (i ≫ s)] [Flat r] [IsAffineHom r]
    (hi : i.IsHypersurface x) (hx : L.Reg x) (rx : ∀ p, IsRegular (x p))
    (rd : ∀ p, IsRegular (δ.t p)) :
    ∃ (Y : Scheme) (f : Y ⟶ X) (b : Y ⟶ T) (y : Y.Raw), Sprout L x s r δ f b y ∧
      IsAffineHom f ∧ IsSFT b ∧ Flat b ∧ ∀ p, IsRegular (y p) := by
  let c := pullback.fst s r
  let g := pullback.snd s r
  obtain ⟨E⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace.assemblyStepTotExists
    (fun _ : Unit => c.lineMap L / g.lineMap δ.L)
  let a := E.π ≫ c
  let m := E.π ≫ g
  have re : (a.lineMap L / m.lineMap δ.L).Reg (E.coord ()) := by
    rw [line_comp,line_comp, ← map_div]; exact E.reg ()
  obtain ⟨Y,j,hj⟩ := ((hx.pull a).sub (by
    simpa using (δ.reg.pull m).mul re :
      (a.lineMap L).Reg (m.rawMap δ.t * E.coord ()))).exists_isHypersurface
  have := hj.closed
  let f := j ≫ a
  let b := j ≫ m
  have sp : Sprout L x s r δ f b (j.rawMap (E.coord ())) := by
    constructor
    · simp [f,b,a,m,c,g,pullback.condition]
    · rw [raw_comp,raw_comp (f := j) (g := m),← map_mul,← sub_eq_zero,← map_sub,hj.eq_zero]
    · rw [line_comp,line_comp (f := j) (g := m),← map_div]; exact re.pull j
    · intro Z u v h w e
      refine (cancel_mono j).mp (E.hom_ext (pullback.hom_ext ?_ ?_) ?_)
      · simp only [Category.assoc]; exact h
      · simp only [Category.assoc]; exact w
      · rintro ⟨⟩; rwa [raw_comp,raw_comp]
    · intro Z u v t w e reg
      obtain ⟨l,hl,ht⟩ := E.universal (pullback.lift _ _ w) (fun _ => t) (fun _ => by
        rwa [map_div,← line_comp,← line_comp,pullback.lift_fst,pullback.lift_snd])
      have h1 : l ≫ a = u := by rw [← Category.assoc,hl,pullback.lift_fst]
      have h2 : l ≫ m = v := by rw [← Category.assoc,hl,pullback.lift_snd]
      obtain ⟨k,h⟩ := hj.lift l (by
        rw [map_sub,map_mul,← raw_comp,h1,← raw_comp,h2,ht,e,sub_self])
      exact ⟨k,by rw [← Category.assoc,h,h1], by rw [← Category.assoc,h,h2],
        by rw [← raw_comp,h,ht]⟩
  have : IsSFT b := {}
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have fb : Flat b := Flat.of_stalkMap _ (fun p => by
    by_cases hp : b p ∈ δ.good
    · exact (good sp hx rx p hp).1
    have sq := IsPullback.of_hasPullback i c
    have := MorphismProperty.of_isPullback (P := @Flat)
      (sq.paste_vert (.of_hasPullback s r)) inferInstance
    have w := IsPullback.of_hasPullback (pullback.snd i c) E.π
    have : Flat (pullback.snd (pullback.snd i c) E.π ≫ m) := by
      rw [← Category.assoc, ← w.w,Category.assoc]
      infer_instance
    exact bad (hi.pull (w.paste_horiz sq)) hj (a.regular_rawMap_of_flat rx) rd p hp)
  have : IsAffineHom c := MorphismProperty.of_isPullback (P := @IsAffineHom) (.flip (.of_hasPullback s r)) inferInstance
  exact ⟨Y,f,b,_,sp,inferInstance,inferInstance,fb,fun p =>
    regular_extend (δ.reg.pull b) sp.reg (fun z hz => (good sp hx rx z
      ((δ.mem_good _).mpr ((isUnit_map_iff (b.mapOs z) _).mp hz))).2)
      p (b.regular_rawMap_of_flat rd p)⟩

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
