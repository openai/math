module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Costs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Unram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Morphism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Basis
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Cyclo

/-!
# Costs in the unramified case. Prime-conductor symbol.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common _root_.CategoryTheory CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

namespace Local

open Quintic.Fiber.Local
open FrameGrid FrameGrid.Side
open scoped LocalNorm

private lemma mapCongr {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {G H : GS R} (Q : Biext G H) {f : R →+* S} {g : R →+* T} {i j : S →+* T}
    {hi : i.comp f = g} {hj : j.comp f = g} (h : i = j) (x) :
    Q.map i hi x = Q.map j hj x := by cases h; rfl

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {k : ℕ+} (N : Nest K k)
local notation "R" => LocalInt K
local notation "L" => AlgebraicClosure K
local notation "f" => algebraMap R N.S

private lemma packet {G H : GS R} (Q : Biext G H) (a : ZMod k.val)
    (s : (Q.obj (algebraMap R R)).E)
    (lift : ∀ y : G.pts R, ∃ x, d k (G.mapPts N.move) false x = G.map f rfl y) :
    let P := Q.obj f
    let t := Q.map f rfl s
    ∃ u : ZMod k.val → P.E, ∃ r : N.Sˣ,
      (∀ i, P.snd (u i) = P.snd t) ∧ P.h.sum (P.snd t) u = r • t ∧
      ∀ i, Q.map _ N.move.comp_algebraMap (u i) = u (i+a) := by
  intro P t
  let φ := N.move
  have ht : Q.map _ φ.comp_algebraMap t = t :=
    (Q.map_map _ rfl _ φ.comp_algebraMap s).trans (mapCongr Q φ.comp_algebraMap s)
  let D : AddMonoid.End (P.h.Slice (P.snd t)) := AddMonoidHom.mk'
    (fun x => ⟨Q.map _ φ.comp_algebraMap x.val, by
      refine (Q.snd_map _ _ _).trans ?_
      rw [x.eq]
      exact (Q.snd_map _ _ t).symm.trans (congrArg _ ht)⟩)
    (fun x y => Slice.ext (Q.map_h _ _ (x.eq.trans y.eq.symm)))
  have step i (x : P.h.Slice (P.snd t)) :
      ((D ^ i) x).val = Q.map _ (φ ^ i).comp_algebraMap x.val := by
    induction i with
    | zero => rw [pow_zero,pow_zero]; exact (Q.map_id _).symm
    | succ i ih =>
      rw [pow_succ', pow_succ']
      exact (congrArg (Q.map _ φ.comp_algebraMap) ih).trans (Q.map_map ..)
  have pow i : (φ^i).toRingHom = φ.toRingHom ^ i := by
    induction i with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ i ih => rw [pow_succ,pow_succ,← ih]; rfl
  have pe : (φ^k.val).toRingHom = RingHom.id _ :=
    (pow _).trans N.period
  have pd : D^k.val = 1 := AddMonoidHom.ext fun x =>
    Slice.ext ((step k.val x).trans ((mapCongr Q pe x.val).trans (Q.map_id _)))
  obtain ⟨x,hx⟩ := lift ((Q.obj _).fst s)
  obtain ⟨r,hr,ht'⟩ := Q.exists_pair x (P.snd t)
  obtain ⟨v,hs,hm⟩ := fan a D pd ⟨r,ht'⟩
  let u i := (v i).val
  have hu i : P.snd (u i) = P.snd t := (v i).eq
  refine ⟨u,_,hu,(P.ratio_smul ?_ (P.snd_h_sum ..)).symm,fun i => congrArg Slice.val (hm i)⟩
  rw [P.fst_h_sum hu]
  let b := P.h.projHom (P.snd t)
  have hb z : b (D z) = G.mapPts φ (b z) := Q.fst_map _ _ _
  change ∑ i, b (v i) = _
  rw [← map_sum, hs, map_d _ b hb]
  exact (congrArg (d k (G.mapPts N.move) false) hr).trans (hx.trans (Q.fst_map _ _ _).symm)

local notation "η" => algebraMap R K
local notation "e" => algebraMap K L
local notation "frb" => localFrob K

private lemma geometric {G H : GS R} {B : GS K} {P : Biext B B}
    {Q : Biext G H} {u : G.bc η ⟶ B} {v : H.bc η ⟶ B}
    (M : (Q.bc η).Morphism P u v)
    (a : ZMod k.val) (s : (Q.obj (algebraMap R R)).E) (h : P.geom.E)
    (he : P.map e rfl (M.app (RingHom.id K) (Q.map η rfl s)) = h)
    (lift : ∀ y : G.pts R, ∃ x, d k (G.mapPts N.move) false x = G.map f rfl y) :
    ∃ t : ZMod k.val → P.geom.E, ∃ r : Lˣ, ‖r.val‖ = 1 ∧
      (∀ i, P.geom.snd (t i) = P.geom.snd h) ∧ P.geom.h.sum (P.geom.snd h) t = r • h ∧
      (∀ g, residueStep k g = 0 → ∀ i, P.act g (t i) = t i) ∧
      ∀ i, P.act frb (t i) = t (i+a) := by
  let F := (Q.mapHom N.inc N.inc_comm).trans (M.grid e)
  have hh : F.app (Q.map f rfl s) = h := by
    refine Eq.trans ?_ ((M.naturality e rfl _).trans he)
    exact congrArg (M.app e) ((Q.map_map f rfl N.inc N.inc_comm s).trans
      ((mapCongr Q N.inc_comm s).trans (Q.map_map η rfl e rfl s).symm))
  have act (σ : N.S →ₐ[R] N.S) (g : GalAbs K)
      (comm : g.toAlgHom.toRingHom.comp N.inc = N.inc.comp σ.toRingHom) (z) :
      P.act g (F.app z) = F.app (Q.map _ σ.comp_algebraMap z) := by
    refine (M.naturality _ g.toAlgHom.comp_algebraMap _).symm.trans (congrArg (M.app e) ?_)
    exact (Q.map_map N.inc N.inc_comm _ _ z).trans ((mapCongr Q comm z).trans
      (Q.map_map _ σ.comp_algebraMap N.inc N.inc_comm z).symm)
  obtain ⟨z,r,hs,hz,hm⟩ := packet N Q a s lift
  refine ⟨fun i => F.app (z i), Units.map N.inc.toMonoidHom r, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm (N.norm_le_one _)
    change 1 ≤ ‖N.inc r.val‖
    calc
      1 = ‖N.inc r.val‖ * ‖N.inc (r⁻¹).val‖ := by rw [← norm_mul, ← map_mul]; simp
      _ ≤ ‖N.inc r.val‖ := mul_le_of_le_one_right (norm_nonneg _) (N.norm_le_one _)
  · intro i
    rw [← hh]
    exact (F.snd_app _).trans ((congrArg _ (hs i)).trans (F.snd_app _).symm)
  · rw [← hh]
    rw [show P.geom.snd _ = _ from F.snd_app _]
    exact (F.app_h_sum hs).symm.trans ((congrArg F.app hz).trans (F.app_smul ..))
  · intro g hg i
    exact (act (.id _ _) g (N.inc_zero g hg) _).trans (congrArg F.app (Q.map_id _))
  · intro i
    exact (act _ _ N.inc_frob _).trans (congrArg F.app (hm i))

end

section

variable {W} {P : Biext E.toGS E.toGS} {y z : E.pts ℚ}
  {h : (P.obj (algebraMap ℚ ℚ)).E}
  (F : W.Window P y z h)

variable (v : Place ℚ)
local notation "K" => v.Completion
local notation "L" => AlgebraicClosure K
local notation "D" => Biext.geom (P.over K)
local notation "h'" => P.map (algebraMap ℚ L) rfl h

private lemma compute
    (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z)
    (hf : (P.obj (algebraMap ℚ ℚ)).fst h = y)
    (hs : (P.obj (algebraMap ℚ ℚ)).snd h = z)
    (t : ZMod n → (D).E) (r : Lˣ)
    (hs' : ∀ i, (D).snd (t i) = (D).snd h')
    (hr : (D).h.sum ((D).snd h') t = r • h')
    (hg : ∀ g i, (P.over K).act g (t i) = t (i + W.χj v.prolong g)) :
    ∃ a : Kˣ, Units.map (algebraMap K L).toMonoidHom a = r ∧ F.cost v = W.symbol v a := by
  obtain ⟨x,hx⟩ := W.exists_tuple v.prolong (fun i => (D).fst (t i))
    (fun g i => ((P.over K).fst_map _ g.toAlgHom.comp_algebraMap (t i)).symm.trans
      (congrArg (D).fst (hg g i)))
  have hx' : W.aug.onPts K x = E.extend ℚ K y := by
    apply E.extend_injective K L
    rw [GS.extend_extend]
    apply (W.sum_tuple v.prolong x).symm.trans
    simp_rw [hx]
    exact ((D).fst_h_sum hs').symm.trans (by rw [hr,(D).fst_smul,← hf]; exact P.fst_map ..)
  have hs'' : (D).snd h' = E.extend ℚ L z := by rw [← hs]; exact P.snd_map ..
  obtain ⟨a,ha,hc⟩ := F.cost_tuple v hy hz v.prolong x hx' t (fun i => (hx i).symm)
    (fun i => (hs' i).trans hs'') hg
  rw [hs''] at hr
  exact ⟨a, (D).smul_injective _ (ha.symm.trans hr), hc⟩

end

variable {p : Nat.Primes}

local notation "K" => ℚ_[p]
local notation "L" => AlgebraicClosure K
local notation "R" => LocalInt K
local notation "B" => E.toGS.bc (algebraMap ℚ K)
local notation "v" => Place.finite (ratPlace p)

lemma symbol_unram (hu : W.Unram p) (a : Kˣ) (ha : ‖(a : K)‖ = 1) :
    W.symbol v a = 0 := by
  have h : (W.weight.restrict (ratProlong p)).Unram :=
    fun g hg => (congrArg (QModZ.ofZMod n) (hu _ ⟨g,hg,rfl⟩)).trans (map_zero _)
  exact (congrArg (Br.bhn.inv K) ((Br.Char.unram_iff_units _).mp h a ha)).trans (map_zero _)

section

variable {W} {P : Biext E.toGS E.toGS} {y z : E.pts ℚ}
  {h : (P.obj (algebraMap ℚ ℚ)).E}
  (F : W.Window P y z h)

lemma cost_unram
    (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z)
    (hf : (P.obj (algebraMap ℚ ℚ)).fst h = y)
    (hs : (P.obj (algebraMap ℚ ℚ)).snd h = z)
    (hu : W.Unram p) (G : GroupModel R B) (hg : W.GoodFor p G)
    {H : GS R} (Q : Biext G.scheme H)
    {u : H.bc (algebraMap R K) ⟶ B}
    (M : (Q.bc (algebraMap R K)).Morphism (P.over K) G.generic u)
    (s : (Q.obj (algebraMap R R)).E)
    (hint : M.app (RingHom.id K) (Q.map (algebraMap R K) rfl s) =
      P.map (algebraMap ℚ K) rfl h) :
    F.cost v = 0 := by
  obtain ⟨N⟩ := Nest.nonempty K ⟨n,NeZero.pos n⟩
  obtain ⟨t,r,hr,hs',ht,hz',hm⟩ := geometric N M (W.χj (ratProlong p) (localFrob K)) s
    (P.map (algebraMap ℚ L) rfl h) (by
      rw [hint]
      let i := IsScalarTower.toAlgHom ℚ K L
      exact (P.map_map _ rfl _ i.comp_algebraMap h).trans (mapCongr P i.comp_algebraMap h))
    (N.trace_lift (C := E.bc (algebraMap ℚ K)) G hg.smooth hg.ft hg.tam)
  have gal := propagate W hu (P.over K).act
    (fun g j x => ((P.over K).map_map _ j.toAlgHom.comp_algebraMap _ g.toAlgHom.comp_algebraMap x).symm)
    t hz' hm
  obtain ⟨a,ha,hc⟩ := compute F v hy hz hf hs t r hs' ht gal
  exact hc.trans (symbol_unram W hu a ((norm_algebraMap' L (a.val : K)).symm.trans
    ((congrArg (fun b : Lˣ => ‖b.val‖) ha).trans hr)))

end

/-! ### Prime conductor -/

private lemma formula (m : ℕ) (hm : m = p.val ^ 1) [NeZero m] (χ : Br.Char K) :
    ∃ f : R →+* ZMod m,
      ∀ ψ : (ZMod m)ˣ →* Multiplicative QModZ, (∀ g, χ.hom g = ψ (cycMod K m g)) →
        ∀ x : Rˣ,
          Br.bhn.inv K (χ.symbol (Units.map (algebraMap R K).toMonoidHom x)) =
          -(ψ (Units.map f.toMonoidHom x)).toAdd := by
  subst m
  let f : R →+* ℤ_[p] :=
    { toFun := fun a => ⟨a.val,a.property⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨(PadicInt.toZModPow 1).comp f, fun ψ h x =>
    Br.inv_symbol_cycMod χ ψ h _ (Units.map f.toMonoidHom x) ?_⟩
  rw [Algebra.norm_self]; rfl

private lemma residue (f : R →+* ZMod p.val) (x : Rˣ) (u : (ZMod p.val)ˣ)
    (hu : IsLocalRing.residue R x.val = ZMod.cast u.val) :
    Units.map f.toMonoidHom x = u := by
  apply Units.ext
  change f x.val = u.val
  have h : x.val - (u.val.val : R) ∈ RingHom.ker f := by
    rw [IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective f (ZMod.ringHom_surjective f)),
      ← IsLocalRing.residue_eq_zero_iff,map_sub,map_natCast,hu,ZMod.cast_eq_val,sub_self]
  rwa [RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_eq_zero] at h

variable (χ : BSDSpec.Conductor.Character p n)
  (hc : ∀ σ, W.χ σ = χ.abs σ)

include hc

lemma split : W.Split (.infinite ratInf) :=
  fun g => congrArg Multiplicative.toAdd ((hc _).trans (χ.abs_arch ratInf g))

lemma unram {q : Nat.Primes} (h : q ≠ p) : W.Unram q :=
  fun g hg => congrArg Multiplicative.toAdd ((hc g).trans (χ.abs_inertia (ratPlace q) h hg))

lemma total : W.Total p := by
  intro a
  obtain ⟨g,hg,e⟩ := χ.abs_inertia_onto (Multiplicative.ofAdd a)
  exact ⟨g,hg,congrArg Multiplicative.toAdd ((hc g).trans e)⟩

lemma symbol_unit (x : Rˣ) (u : (ZMod p.val)ˣ)
    (hu : IsLocalRing.residue R x.val = ZMod.cast u.val) :
    W.symbol v (Units.map (algebraMap R K).toMonoidHom x) =
      -QModZ.ofZMod n (χ u) := by
  let i := ratProlong p
  obtain ⟨f,hf⟩ := formula p.val (pow_one _).symm (W.weight.restrict i)
  let ψ := (QModZ.ofZMod n).toMultiplicative.comp χ.hom
  refine (hf ψ ?_ x).trans (by rw [residue f x u hu]; rfl)
  intro g
  rw [cycMod_restrict g (GalAbs.restrict i g) i.toRingHom
    (fun a => (GalAbs.restrict_apply _ _ a).symm)]
  exact congrArg (QModZ.ofZMod n).toMultiplicative ((hc _).trans (χ.abs_apply _))

lemma symbol_uniformizer (x : Kˣ) (hx : x.val = p.val) :
    W.symbol v x = 0 := by
  let a : ℚˣ := Units.mk0 p.val (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  let y (w : Place ℚ) := Units.map (algebraMap ℚ w.Completion).toMonoidHom a
  have h (q : Nat.Primes) : ((y (.finite (ratPlace q))).val : ℚ_[q]) = p.val :=
    map_natCast (algebraMap ℚ ℚ_[q]) _
  rw [show x = y v from Units.ext (hx.trans (h p).symm)]
  refine (finsum_eq_single (fun w => W.symbol w (y w)) v ?_).symm.trans (W.symbol_sum a)
  intro w hw
  cases w with
  | infinite _ => exact W.symbol_split _ (split W χ hc) _
  | finite q =>
    change Nat.Primes at q
    have hq : q ≠ p := fun e => hw (congrArg _ e)
    apply symbol_unram W (unram W χ hc hq)
    exact (congrArg (norm : ℚ_[q] → ℝ) (h q)).trans (Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes q.prop p.prop).mpr (fun e => hq (Subtype.ext e))))

end Local
end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
