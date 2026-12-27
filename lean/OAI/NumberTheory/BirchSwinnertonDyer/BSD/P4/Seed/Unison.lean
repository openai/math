module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Helm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Leg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Teich

/-!
# Detecting a window operator on a leg
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open P2 P3 _root_.MeasureTheory MeasureTheory Common.Hodge SharedCat

variable {p : Nat.Primes} {K : Skin p} {k : ℕ} {I : NonemptyInterval ℝ}

abbrev lo (I : NonemptyInterval ℝ) := Real.log I.fst
abbrev hi (I : NonemptyInterval ℝ) := Real.log I.snd


namespace On
variable (h : On K k I)
include h

lemma ordered : lo I ≤ hi I :=
  Real.log_le_log h.pos I.fst_le_snd

lemma end_pos : 0 < I.snd := h.pos.trans_le I.fst_le_snd

lemma exp_eq :
    (⟨⟨Real.exp (lo I), Real.exp (hi I)⟩,Real.exp_le_exp.mpr h.ordered⟩ : NonemptyInterval ℝ) = I := by
  apply NonemptyInterval.ext
  apply Prod.ext
  · exact Real.exp_log h.pos
  · exact Real.exp_log h.end_pos

lemma one {θ} (ht : θ ∈ K.1) (j : ℤ) :
    freqVal θ j ∈ Set.Ico (lo I) (hi I) ↔ j = k := by
  have hk : freqVal θ k ∈ Set.Ico (lo I) (hi I) :=
    ⟨(Real.log_le_iff_le_exp h.pos).mpr (h.span θ ht).1,
      (Real.lt_log_iff_exp_lt h.end_pos).mpr (h.span θ ht).2⟩
  have b : hi I ≤ lo I + Phase.period p := by
    refine (Real.log_le_log h.end_pos h.short).trans ?_
    rw [Real.log_mul (by exact_mod_cast p.property.ne_zero) h.pos.ne', add_comm]
    exact le_rfl
  have first (l : ℤ) (hl : freqVal θ l ∈ Set.Ico (lo I) (hi I)) :
      freq p (lo I) θ = l := (freq_apply_eq θ).mpr ⟨hl.1,hl.2.trans_le b⟩
  exact ⟨fun hj => (first j hj).symm.trans (first k hk),fun e => e.symm ▸ hk⟩


lemma sector_xi {θ} (ht : θ ∈ K.1) :
    Leg.xi p (Leg.band (lo I) (hi I)) θ = AInf.xi p k := by
  have s : freqs p (lo I) (hi I) θ = {(k : ℤ)} := by
    ext
    rw [mem_freqs,h.one ht,Finset.mem_singleton]
  rw [Leg.xi_prod _ _ (Leg.support_profile_band θ h.ordered).subset,
    s,Finset.prod_singleton,Leg.profile_band θ h.ordered,s,ite_eq_left (Finset.mem_singleton_self _)]
  exact pow_one _

end On

def playback (p : Nat.Primes) (z : Qbar) : SimpleFunc (Phase p) (Cp p) where
  toFun θ := θ.readRep z
  measurableSet_fiber' x := Phase.measurableSet_readRep z {x}
  finite_range' := by
    let v : Qbar → Cp p := fun a => algebraMap (PadicAlgCl p) (Cp p) ((ratPlace p).prolong a)
    have h := (PhasePlace.isLocallyConstant_apply z).range_finite
    refine (h.image v).subset ?_
    rintro _ ⟨θ,rfl⟩
    exact ⟨_,⟨θ.rep.g⁻¹,rfl⟩,rfl⟩

private lemma note (k : ℕ) : ∃ f : Cp p → AInf p, ∀ x, ‖x‖ ≤ (p : ℝ)⁻¹ →
    (p : Cp p) * (AInf.leg k (f x) : Cp p) = x := by
  have hp : ‖(p : Cp p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap', Padic.norm_p]
  have nz : (p : Cp p) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  suffices ∀ x : Cp p, ∃ y : AInf p, ‖x‖ ≤ (p : ℝ)⁻¹ →
      (p : Cp p) * (AInf.leg k y : Cp p) = x from Classical.skolem.mp this
  intro x
  by_cases h : ‖x‖ ≤ (p : ℝ)⁻¹
  · have h' : ‖x / p‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr nz), hp]; exact h
    obtain ⟨a,ha⟩ := AInf.leg_surjective p k ⟨x/p,h'⟩
    exact ⟨a,fun _ => by rw [ha]; exact mul_div_cancel₀ x nz⟩
  · exact ⟨0, fun he => (h he).elim⟩

/-- Agreement after multiplying through by a denominator d. -/
def Chime (s : Skin p) (k : ℕ) (b d : Mist p) (z : Qbar) : Prop :=
  ∀ θ ∈ s.1, dist (AInf.leg k (b θ) : Cp p) ((AInf.leg k (d θ) : Cp p) * hear θ z) ≤
    (p.val : ℝ)⁻¹

lemma Chime.exactify (h : On K k I) {b d z} (hb : Chime K k b d z) :
    ∃ c, Mist.red p 1 c = Mist.red p 1 (coin K * b) ∧
    ∀ θ j, freqVal θ j ∈ Set.Ico (lo I) (hi I) →
      (AInf.leg j (c θ) : Cp p) = (AInf.leg j ((coin K * d) θ) : Cp p) * θ.readRep z := by
  obtain ⟨f,hf⟩ := note (p := p) k
  let t (a : AInf p) := (AInf.leg k a : Cp p)
  let e := d.map t * playback p z - b.map t
  let g := b + e.map fun x => (p : AInf p) * f x
  refine ⟨coin K * g,?_,?_⟩
  · ext θ
    simp only [Mist.red_apply,SimpleFunc.mul_apply,g,SimpleFunc.add_apply,
      SimpleFunc.map_apply,map_mul,map_add,map_natCast,WInt.p_eq_zero,zero_mul,add_zero]
  intro θ j hj
  rw [SimpleFunc.mul_apply,map_mul,SimpleFunc.mul_apply,coin_apply]
  split
  · rename_i hθ
    have eθ : e θ = (AInf.leg k (d θ) : Cp p) * θ.readRep z - (AInf.leg k (b θ) : Cp p) := rfl
    have small : ‖e θ‖ ≤ (p : ℝ)⁻¹ := by
      rw [eθ, ← dist_eq_norm,dist_comm]; exact hb θ hθ
    rw [(h.one hθ j).mp hj]
    simp [g]
    rw [hf _ small,eθ, add_sub_cancel]
  · simp


open _root_.CategoryTheory CategoryTheory Category Limits

namespace Joint

open QSlot

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Abelian C] {X : T ⥤ C}
    {d : T} (f : Sat X X d) (hd : 0 ≤ d)
    {ps : List (Cut T)}
    (a b : TowerEnd X ps)

abbrev shade {qs} (l : Live X ps qs) : Sat (QSlot X qs) (QSlot X qs) d :=
  (f.qslot qs).append (TowerEnd.slot qs l a)

@[reassoc] lemma shade_res {qs rs} (l : Live X ps qs) (h : Restr X qs rs)
    (x y hy) :
    (res X qs rs h).app x ≫ (shade f a (l.res h)).app x y hy =
    (shade f a l).app x y hy ≫ (res X qs rs h).app y := by
  rw [shade,shade,Sat.append_app,Sat.append_app,← assoc,Sat.res_qslot,assoc,
    ← NatTrans.comp_app,TowerEnd.res_slot,NatTrans.comp_app,assoc]


lemma shade_unit {qs} (l : Live X ps qs) :
    shade ((Sat.id _).relax hd) b l =
      (Sat.ofNat (TowerEnd.slot qs l b)).relax hd := by
  ext
  rw [shade,Sat.relax_qslot,Sat.id_qslot,Sat.append_app,Sat.relax_app,
    Sat.relax_app,Sat.id_app,Sat.ofNat_app,NatTrans.naturality]

variable {i j : Cut T} (u : Live X ps [i]) (v : Live X ps [j])

lemma send (m) (aa : m*a = a) (ab : m*b = b)
    (z : ∀ y, inc (QSlot X [j]) i y ≫ (TowerEnd.slot _ v m).app y = 0)
    (e : shade f a u = (Sat.ofNat (TowerEnd.slot _ u b)).relax hd) :
    shade f a v = (Sat.ofNat (TowerEnd.slot _ v b)).relax hd := by
  let g := (Sat.id X).relax hd
  rw [← shade_unit] at e ⊢
  have h₁ : Restr X [i] [i,j] := killed_of_subset _ (by simp)
  have h₂ : Restr X [j] [i,j] := killed_of_subset _ (by simp)
  have both : shade f a (v.res h₂) = shade g b (v.res h₂) := by
    ext x
    rw [← cancel_epi ((res X _ _ h₁).app x), shade_res f a u h₁, shade_res g b u h₁, e]
  apply Sat.ext
  intro x y hy
  have kill : Kills (QSlot X [j]) [i,j] ((TowerEnd.slot _ v m).app y) := by
    intro k hk
    simp at hk
    rcases hk with rfl|rfl
    · exact z y
    · rw [killed X List.mem_cons_self y,zero_comp]
  obtain ⟨t,ht⟩ := (res_isQuotient h₂ y).factors _ kill
  have join (r) (c) (ac : m*c = c) :
      (shade r c v).app x y hy =
        (res X _ _ h₂).app x ≫ (shade r c (v.res h₂)).app x y hy ≫ t := by
    rw [shade_res_assoc r c v,ht,shade,Sat.append_app,assoc,← NatTrans.comp_app,
      ← End.mul_def, ← map_mul, ac]
  rw [join f a aa,join g b ab,both]

end Joint


namespace Loom
variable {R : Realization} [R.World] (w : Loom R p)

/-- A high frequency equation acts by zero mod p. -/
lemma mute (g : w.Large k) :
    w.humid 1 (SimpleFunc.const _ (AInf.xi p k)) = 0 := by
  let S := w.table 1
  let x := AInf.red (AInf.xi p k)
  let b := SimpleFunc.const (Phase p) x
  have eq : b.map (WInt.teich p 1) = Mist.red p 1 (SimpleFunc.const _ (AInf.xi p k)) := by
    ext
    apply (WInt.redEquiv p).injective
    simp only [b, SimpleFunc.map_apply, SimpleFunc.const_apply, Mist.red_apply,
      WInt.redEquiv_apply, WInt.red_teich, WInt.red_map, x]
  have d := S.teich_duration_slot 1 () b (fun _ => AInf.red_xi_ne_zero _ _)
    ((w.moored 1).live 1)
  rw [eq] at d
  apply d.killed_iff.mp
  refine (QSlot.killed (S.X 1) List.mem_cons_self).mono ?_

  change _ ≤ STw.plainCut (durationPin () _)
  rw [durationPin_valuationCut_const]
  apply STw.width_le_exp
  have e : Duration.exponentOf x.val = (p.val : ℝ)^k := by
    unfold x Duration.exponentOf
    rw [AInf.valp_red_xi]
    exact zpow_natCast _ _
  change w.d ≤ Duration.exponentOf x.val / _ * _
  rw [e, mul_comm, ← mul_div_assoc]
  exact g


lemma mute_leg (h : On K k I) (g : w.Large k) (y) :
    QSlot.inc (w.slot 1) (STw.logCut p h.ordered) y ≫ (w.humid 1 (coin K)).app y = 0 := by
  let S := w.table 1
  let a : Cut Leg := ⟨Leg.band (lo I) (hi I),Leg.band_nonneg.mpr h.ordered⟩
  let b := Leg.xi p a.1
  have d : Patch.NatDuration (w.humid 1 b) (STw.logCut p h.ordered) :=
    S.xi_duration_slot 1 () a ((w.moored 1).live 1)
  obtain ⟨e,eq⟩ := d.factor_app y
  rw [← cancel_epi e.hom, ← assoc, ← eq, ← NatTrans.comp_app, ← End.mul_def,
    ← map_mul, coin_mul K (b := SimpleFunc.const _ (AInf.xi p k)) (fun _ ht => h.sector_xi ht),
    map_mul,w.mute g,mul_zero,comp_zero]
  rfl


lemma helm_chime {d s t} (hd : Allows p d s t)
    (dn : 0 ≤ d) (ht : t ≤ s) {f : R.OSat w.dir d}
    {z} (hf : (R.ops w.dir).Plays (PGood p) f.motion I z)
    (g : w.Large k) (h : On K k I)
    {b D} (hb : Chime K k b D z) :
    w.scan 1 s t f ≫ w.helm 1 t (coin K * D) =
    (R.eye p 1).map (w.pipe s t) ≫ w.helm 1 t (coin K * b) := by
  apply w.helm_resolve 1 hd dn ht f
  let S := w.table 1
  let a := coin K
  obtain ⟨c,ce,cz⟩ := hb.exactify h
  have u : QSlot.Live (S.X 1) [S.net.c ()] [STw.logCut p h.ordered] :=
    (S.moored_leg ..).live _
  have eq := S.wind_plays 1 h.ordered dn u (f := f) (by rw [h.exp_eq]; exact hf) cz
  have ma : S.mist 1 () u c = S.mist 1 () u (a*b) := by
    exact congrArg (fun x => TowerEnd.slot _ u ((S.sky 1).op () x)) ce
  rw [ma] at eq
  have mul : a*a = a := (coin_inf K K).symm.trans (by rw [inf_idem])
  let r := ((S.sky 1).op ()).comp (Mist.red p 1)
  exact Joint.send (S.wind 1 f) _ (r (a*D)) (r (a*b)) u ((w.moored 1).live 1)
    (r a) (by rw [← map_mul, ← mul_assoc,mul]) (by rw [← map_mul, ← mul_assoc,mul]) (w.mute_leg h g) eq

lemma helm_detect {d s t} (hd : Allows p d s t)
    (dn : 0 ≤ d) (ht : t ≤ s) {f : R.OSat w.dir d}
    {z} (hf : (R.ops w.dir).Plays (PGood p) f.motion I z)
    (g : w.Large k) (h : On K k I)
    {b} (hb : Echo K k b z) :
    w.scan 1 s t f ≫ w.helm 1 t (coin K) =
    (R.eye p 1).map (w.pipe s t) ≫ w.helm 1 t (coin K * b) := by
  have hc : Chime K k b 1 z := fun θ h => by simpa using hb θ h
  simpa only [mul_one] using w.helm_chime hd dn ht hf g h hc

end Loom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
