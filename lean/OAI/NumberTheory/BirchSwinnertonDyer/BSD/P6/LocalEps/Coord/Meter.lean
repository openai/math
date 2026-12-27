module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Gap.Scale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Module Band
open scoped TensorProduct BSD.ModuleTop

namespace Coord

variable {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]
  (c : Coord V) (n : ℕ)


/-- t^n as a patch. -/
def chime : Patch (c.twist n) c where
  dr := BDR.t p ^ n • LinearMap.id
  raw :=
    { toFun := fun x => B.put p (B.period p) ^ n • x
      map_add' := smul_add _
      map_smul' := smul_comm _
      cont := by fun_prop }
  lip :=
    { toFun := fun x => B.t p tip ^ n • x
      map_add' := smul_add _
      map_smul' := smul_comm _
      cont := by fun_prop }
  gal g x := by
    change BDR.t p ^ n • Periods.gal _ _ g x = _
    let y := BDR.t p ^ n • x
    have hy : BDR.t p ^ (-(n:ℤ)) • y = x := by
      rw [zpow_neg,zpow_natCast]
      exact inv_smul_smul₀ (pow_ne_zero _ (BDR.t_ne_zero _)) x
    nth_rw 1 [← hy]
    rw [Periods.gal_twist_period,zpow_neg,zpow_natCast,
      smul_inv_smul₀ (pow_ne_zero _ (BDR.t_ne_zero _))]
    rfl
  plate x := by
    apply c.row.injective
    funext i
    change c.row (c.view _) i = c.row (BDR.t p ^ n • c.view x) i
    rw [row_view,map_smul,Pi.smul_apply,row_view]
    exact B.wipe_see n (x i)
  low x := by
    funext i
    change B.t p tip ^ n * B.L p (x i) =
      B.L p (B.put p (B.period p)^n * x i)
    rw [map_mul,map_pow,B.L_put]
    have : B.left p (B.period p) = B.t p tip := B.res_t _
    rw [this]

lemma chime_dr : Function.Bijective (c.chime n).dr :=
  ((BDR.t_ne_zero p).isUnit.pow n).smul_bijective

lemma chime_fil (x) :
    (c.chime n).dr x ∈ Periods.fil p V n ↔ x ∈ Periods.fil p (V.tateTwist p n) 0 := by
  rw [Periods.mem_fil,Periods.mem_fil]
  refine forall_congr' fun l => ?_
  change BDR.t p ^ n * x l ∈ _ ↔ _
  rw [mul_comm,← zpow_natCast,BDR.mul_t_mem_fil_iff,sub_self]

lemma chime_regular : (c.chime n).Regular := fun x hx =>
  Periods.fil_anti p V (Int.natCast_nonneg n) ((c.chime_fil n x).mpr hx)

lemma chime_dr_twist (x) :
    (c.chime n).dr (DR.twist (base p) V n x).val = x.val := by
  rw [D.val_twist,zpow_neg,zpow_natCast]
  exact smul_inv_smul₀ (pow_ne_zero n (BDR.t_ne_zero p)) x.val

lemma chime_raw : Function.Bijective (c.chime n).raw :=
  ((B.put_unit p).pow n).smul_bijective

lemma chime_block : Function.Bijective (c.chime n).block := by
  refine ⟨fun x y he => Subtype.ext ((c.chime_raw n).1 (congrArg Subtype.val he)), ?_⟩
  intro y
  obtain ⟨x,hx⟩ := (c.chime_raw n).2 y.val
  refine ⟨⟨x,((c.twist n).mem_ClearD _).mpr fun g hg => (c.chime_raw n).1 ?_⟩, Subtype.ext hx⟩
  rw [Patch.mer,hx]
  exact (c.mem_ClearD _).mp y.property g hg

lemma chime_end :
    (c.chime n).endMap = c.timesT n (core_lo p) := rfl

lemma chime_bind :
    (c.chime n).bind (c.chime_regular n) = c.timesT n le_rfl := by
  refine ContinuousLinearMap.ext fun x => c.inD_inj ?_
  rw [Patch.bind_spec]
  refine Subtype.ext (funext fun i => ?_)
  change B.put p (B.period p) ^ n * B.put p _ =
    B.put p (B.period p ^ n * _)
  rw [map_mul,map_pow]
  rfl

lemma chime_inD (x) :
    c.inD (c.timesT n le_rfl x) = (c.chime n).block ((c.twist n).inD x) := by
  rw [← chime_bind,Patch.bind_spec]

lemma chime_rD (x) :
    c.rD ((c.chime n).block x) =
      (p.val:ℚ_[p])^n • (c.chime n).endMap ((c.twist n).rD x) := by
  refine Subtype.ext (funext fun i => ?_)
  change B.R p (B.put p (B.period p)^n * x.val i) =
    (p.val:ℚ_[p])^n • (B.t p tip ^ n * B.R p (x.val i))
  have : B.turn p (B.period p) = p.val * B.t p tip := B.phi_t _
  rw [map_mul,map_pow,B.R_put,this,mul_pow,Algebra.smul_def,map_pow,map_natCast,mul_assoc]

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]

variable (R) in
lemma chime_cover :
    ((c.chime n).beam (c.chime_regular n)).Covers (fun _ => 1) ((p.val:R)^n) 1 :=
  Patch.beam_covers _ _ _ (c.chime_rD n) _ _ (by simp [Algebra.smul_def])

lemma chime_tone (w : R) : c.tone n w = (c.chime_cover n R).ray w := by
  apply Trio.Map.ext <;>
    dsimp only [Beam.Covers.ray] <;>
    simp only [Patch.beam_north,Patch.beam_south,chime_end,chime_bind] <;> rfl

def hum := (c.chime n).thread (c.chime_regular n)

private lemma one_hum {A X : Type} [Monoid A] [AddCommMonoid X] [MulAction A X]
    (f : Unit → X) : (∑ i, (1:A) • f i) = f () := by simp

lemma tone_lead (r : R) (x) :
    (c.tone n 0).z ((c.twist n).leadZ _ (r ⊗ₜ x)) = c.leadZ 1 (r ⊗ₜ c.hum n x) := by
  have h := congrArg
    (fun f => Trio.Map.z f ((c.twist n).leadZ ((p.val:R)^n) (r ⊗ₜ x)))
    (c.chime_tone n (0:R))
  refine h.trans ?_
  refine Subtype.ext ?_
  change ((c.chime_cover n R).ray 0).f1 ((c.twist n).lead _ (r ⊗ₜ x)) = _
  have h' := (c.chime_cover n R).leadRay r x
  exact h'.trans (congrArg (c.lead 1) (one_hum _))

variable [CompleteSpace R]

lemma tone_exp_impl (r : R) (x) :
    (c.tone n 0).h1 ((c.twist n).exp _ (r ⊗ₜ DR.twist (base p) V n x)) =
      c.exp 1 (r ⊗ₜ x) := by
  have he : (c.chime n).stage (DR.twist (base p) V n x) = x := D.ext (c.chime_dr_twist n x)
  rw [chime_tone,Beam.Covers.expRay,Patch.beam_shade,he]

omit [IsModuleTopology ℚ_[p] V] [CompleteSpace R] in
lemma lead_cloth (a r : R) (x : c.skein) (y) (h : c.cloth x = c.inD y) :
    c.leadZ a (r ⊗ₜ x) = (c.cube a 0).d0' (Box.tmul r y) := by
  have he : c.cloth x = c.cloth (c.needle y) := h
  have hw : c.woven x = c.woven (c.needle y) := c.inD_inj
    (by rw [woven_spec,woven_spec,he])
  apply Subtype.ext
  change c.lead a _ = (c.cube a 0).d0 _
  rw [← Box.bulk_tmul p,← lead_needle,LinearMap.baseChange_tmul,
    lead_tmul,lead_tmul,hw,
    show c.short x = c.short (c.needle y) from congrArg c.lD he,
    show c.long x = c.long (c.needle y) from congrArg c.rD he]

/-- For d∈Fil⁰, Exponentiate in the twist, then apply tone. The result is exact
at cochain level, with primitive of jet -d (scaled on both sides by r). -/
lemma tone_hush (r : R) (d : DR (base p) V) (hd : d.val ∈ Periods.fil p V 0) :
    ∃ x y, ((c.twist n).cube ((p.val:R)^n) 0).q1 x =
        (c.twist n).exp _ (r ⊗ₜ DR.twist (base p) V n d) ∧
      (c.tone n 0).z x = (c.cube 1 0).d0' (Box.tmul r y) ∧
      c.vD (c.inD y) + d.val ∈ Periods.fil p V n := by
  obtain ⟨x,hx⟩ := (c.twist n).onto_flag (DR.twist (base p) V n d)
  have hm : c.vD (c.cloth (c.hum n x)) + d.val ∈ Periods.fil p V n := by
    have h := (c.chime_fil n _).mpr ((c.twist n).cloth_mem x)
    have he := congrArg₂ (· + ·)
      ((c.chime n).block_vD ((c.twist n).cloth x)).symm
      ((congrArg (fun b : DR (base p) (V.tateTwist p n) => (c.chime n).dr b.val)
        hx).trans (c.chime_dr_twist n d))
    exact (congrArg (· ∈ Periods.fil p V n) ((map_add ..).trans he)).mp h
  obtain ⟨y,hy⟩ := (c.inD_range (c.cloth (c.hum n x))).mp (by
    have h := Periods.fil_anti p V (Int.natCast_nonneg n) hm
    simpa only [add_sub_cancel_right] using (Periods.fil p V 0).sub_mem h hd)
  refine ⟨(c.twist n).leadZ _ (r ⊗ₜ x), y, ?_, ?_, hy.symm ▸ hm⟩
  · exact ((c.twist n).exp_skein _ _ _).symm.trans
      (congrArg (fun b => (c.twist n).exp _ (r ⊗ₜ b)) hx)
  · exact (tone_lead ..).trans (c.lead_cloth _ _ _ _ hy.symm)

end Coord
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Module Band
open scoped TensorProduct BSD.ModuleTop

namespace Coord

variable {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]
  (c : Coord V) (n : ℕ)

omit [IsModuleTopology ℚ_[p] V] in
lemma fixed_inD (x) :
    c.vD (c.inD x) ∈ Periods.fil p V 0 ∧
    ∀ g ∈ H' p, Periods.gal (base p) V g (c.vD (c.inD x)) = c.vD (c.inD x) := by
  refine ⟨(c.inD_range _).mpr ⟨_,rfl⟩, fun g hg => ?_⟩
  rw [← vD_gD,gD_inD,show c.gal g x = x from Subtype.ext (x.property g hg)]

lemma chime_span (x) :
    c.vD (c.inD x) ∈ Periods.fil p V n ↔ ∃ y, c.timesT n le_rfl y = x := by
  obtain ⟨z,hz⟩ := (c.chime_block n).2 (c.inD x)
  rw [← hz, Patch.block_vD,chime_fil,inD_range]
  refine exists_congr (fun y => ?_)
  rw [← (c.chime_block n).1.eq_iff, hz, ← chime_inD,c.inD_inj.eq_iff]

lemma chime_injective : Function.Injective (c.timesT n le_rfl) := by
  intro x y h
  rw [← c.inD_inj.eq_iff,chime_inD,chime_inD,(c.chime_block n).1.eq_iff,
    (c.twist n).inD_inj.eq_iff] at h
  exact h

lemma lift_jet (y) (hy : y ∈ Periods.fil p V 0)
    (hi : ∀ g ∈ H' p, Periods.gal (base p) V g y - y ∈ Periods.fil p V n) :
    ∃ x, c.vD (c.inD x) - y ∈ Periods.fil p V n := by
  obtain ⟨z,rfl⟩ := (c.chime_dr n).2 y
  obtain ⟨x,hx⟩ := (c.twist n).see_mod_D z (fun g hg => (c.chime_fil n _).mp (by
    rw [map_sub,Patch.gal]
    exact hi g hg))
  have h := (c.chime_fil n _).mpr hx
  rw [map_sub,← Patch.block_vD] at h
  obtain ⟨b,hb⟩ := (c.inD_range ((c.chime n).block x)).mp (by
    simpa only [sub_add_cancel] using (Periods.fil p V 0).add_mem
      (Periods.fil_anti p V (Int.natCast_nonneg n) h) hy)
  exact ⟨b,hb.symm ▸ h⟩

/-- Vertical jet module. `chip` models jet passage for H'-fixed regular periods. -/
structure Meter where
  E : Type
  [grp : NormedAddCommGroup E]
  [vec : NormedSpace ℚ_[p] E]
  [ultra : IsUltrametricDist E]
  [full : CompleteSpace E]
  beat : E →L[ℚ_[p]] E
  due : c.D (core p) →L[ℚ_[p]] E
  pair : PairExact (c.timesT n le_rfl) due
  chip : Periods p V →ₗ[ℚ_[p]] E
  cut (x) : due x = chip (c.vD (c.inD x))
  low {x} : x ∈ Periods.fil p V n → chip x = 0
  clock {x} (hx : x ∈ Periods.fil p V 0)
    (hi : ∀ g ∈ H' p, Periods.gal (base p) V g x = x) :
    chip (Periods.gal (base p) V (gamma p) x) = beat (chip x)

attribute [instance] Meter.grp Meter.vec Meter.ultra Meter.full

section
open Gap
variable {ι : Type} [Fintype ι] (S : Scale V ι)

omit [IsModuleTopology ℚ_[p] V] in
lemma meter_good (x) : (S.twist n).Good (c.vD (c.inD x)) :=
  (S.twist n).good_fix ((S.twist_wide ..).mpr (c.fixed_inD x).1) (c.fixed_inD x).2

def meterDue : c.D (core p) →L[ℚ_[p]] (S.twist n).Pay :=
  ⟨(S.twist n).cash.comp (c.vD.comp c.inD.toLinearMap),
    (S.twist n).cash_continuous c LinearMap.id (fun _ hx => (S.twist_wide ..).mpr hx)
      (c.meter_good n S)⟩

lemma meter_pair : PairExact (c.timesT n le_rfl) (c.meterDue n S) where
  inj := c.chime_injective n
  exact x := ((S.twist n).cash_ker (c.meter_good n S x)).trans
    ((S.twist_thin ..).trans (c.chime_span n x))
  onto y := by
    obtain ⟨z,⟨hz,hi⟩,he⟩ := (S.twist n).cash_onto y
    obtain ⟨x,hx⟩ := c.lift_jet n z ((S.twist_wide ..).mp hz)
      (fun g hg => (S.twist_thin ..).mp (hi g hg))
    exact ⟨x,((S.twist n).cash_eq ((S.twist_thin ..).mpr hx)).trans he⟩

def meter : c.Meter n where
  E := (S.twist n).Pay
  beat := (S.twist n).run
  due := c.meterDue n S
  pair := c.meter_pair n S
  chip := (S.twist n).cash
  cut _ := rfl
  low {x} hx := by
    have ht := (S.twist_thin n x).mpr hx
    exact ((S.twist n).cash_ker ((S.twist n).thin_good ht)).mpr ht
  clock hx hi := (S.twist n).cash_gamma ((S.twist n).good_fix ((S.twist_wide ..).mpr hx) hi)

lemma exists_meter (h : IsDR (base p) V) : Nonempty (c.Meter n) :=
  (Scale.exists_coord c h).map (c.meter n)

end

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]

namespace Meter
variable {c n} (M : c.Meter n)

variable (R) in
def wire : Box R (c.D (core p)) →ₗ[R] Box R M.E :=
  (Box.right p R M.due).toLinearMap

def pulse (w : R) := drift (1+w) M.beat

lemma due_gamma (x) : M.due (c.gal (gamma p) x) = M.beat (M.due x) := by
  rw [cut,cut, ← gD_inD,vD_gD]
  exact M.clock (c.fixed_inD x).1 (c.fixed_inD x).2

lemma fringe (w : R) :
    Trio.Fringe (c.tone n w) (M.wire R) (M.pulse w)
      (LinearEquiv.refl ..) (LinearEquiv.refl ..) where
  pair0 := M.pair.box R _ _
  mix _ := rfl
  right := Box.right_bij R _ (c.timesT_bijective n (core_lo p) (by norm_num [Band.c]))
  left x := (Drift.map M.due M.due_gamma x (v := 1+w)).symm

def send (w : R) := (M.fringe w).out

end Meter

open Gap

variable [CompleteSpace R]

lemma tone_arrow_impl [IsDomain R] [NormOneClass R] (w : R) (hw : ‖w‖ < 1)
    (hV : IsDR (base p) V)
    {ι : Type} [Fintype ι] {d : Module.Basis ι ℚ_[p] (DR (base p) V)} {wt : ι → ℤ}
    (hd : DR.Adapted (K := base p) (V := V) d wt)
    (hf : ∀ (i : ι) (k : Fin n), ell p w + ((wt i : R) + k.val) ≠ 0) :
    Trio.Arrow (c.tone n w)
      (fun ik : ι × Fin n => ell p w + ((wt ik.1 : R) + ik.2.val)) := by
  let S : Scale V ι := ⟨hV,d,wt,hd⟩
  apply ((c.meter n S).fringe w).arrow
  have h := wave_ticket p wt (fun _ => n) w hw (fun s => hf s.1 s.2)
  exact h.transport
    { toFun := fun f ik => f ⟨ik.1,ik.2⟩
      invFun := fun f s => f (s.1,s.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

end Coord
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
