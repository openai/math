module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WidthAPI
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.FinPlace.RowSource
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Cyclo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Scene
public import OAI.NumberTheory.Langlands.AR.Room
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Palettes.Good.Palettes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Tune
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PartOut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.CrossBill
import OAI.NumberTheory.Langlands.ResonanceBridge

/-!
# Resonance carries triangle specialization

Work with cuts over pooled field F by Scene, but localize at a finer
field's place on both pages. Transfer by bill Send and strip disjointness.
Then pool places on second side as well.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

open Mixed

private lemma pool {R : Arith} [R.Grouping] {ι : Type} {u : R.Place} {v : ι → R.Place}
    (h : u.Groups v) {l t} {X : R.C}
    {x y : Sb (u.reduce l t X)}
    (le : ∀ i, (u.partOut (v i) l t X).push x ≤ (u.partOut (v i) l t X).push y) :
    x ≤ y := by
  have : Finite ι := h.finite
  let := Fintype.ofFinite ι
  intro z hz
  rw [← Mor.aid_apply z, ← h.api.sum_proj (u.isLocal_reduce ..), Mor.sum_apply]
  apply y.sum_mem
  intro i _
  rw [← (h.sector i).out_in_apply]
  specialize le i
  rw [(h.sector i).partOut_push y] at le
  exact le (Mor.mem_push.mpr ⟨z,hz,rfl⟩)

namespace Station.Scene

variable {g : ℕ} {τ : PlaceTower} {B : Base} [B.R.Full]
variable {M : Press g τ} {k : ℕ} {W V Z : Width g} {a b d : Vec g}
variable {F : GField} {S : Station B M k W a} {D : ScorePair (Cut M W a F) S.X.Cut}
variable [B.R.Grouping] [Win.RoomAPI]
variable (s : Scene S D) (good : Palettes.Good B.pal Set.univ) (e : F ≤ τ.K k)
variable (v : FinPlace F)
include s good e
variable {l t : ℝ}

lemma apart {x y x' y'} (hx : D.cut x x') (hy : D.cut y y') (lt : l ≤ t)
    (left : ∀ r : Glass τ F, r.place = v → r.sp x ⊓ r.sp y = ⊥) :
    Tri.sp B S.toHub F v l t x' ⊓ Tri.sp B S.toHub F v l t y' = ⊥ := by
  have g := good.groups trivial trivial e v
  rw [show Tri.sp B S.toHub F v l t = ((B.pal F).spec v).sp l t S.X from rfl]
  apply bot_unique; apply pool g.1
  intro w
  rw [Mor.push_bot,(g.1.sector w).partOut_push_inf,g.2 w,g.2 w]
  let := good.spec trivial w.val
  let Q := (M.ar k).rooms (M.shift k) w.val (Page W a F)
  have h := ((s.resonate.prism_bills w.val Q).strip_disjoint_iff hx hy).mp
    (fun u hu => by
      rw [Q.prism_strip,Q.prism_strip,← Q.lift_inf]
      have a := left (Port.look ⟨k,e,w.val⟩ hu) w.property
      apply (congrArg _ a).trans
      exact (Q.lift_bot 0 u).trans (shift_zero _))
    (t-l) (sub_nonneg.mpr lt)
  have hh := shift_mono h.le (le_refl l)
  rw [shift_inf, Prism.shift_strip, Prism.shift_strip,zero_add,sub_add_cancel,
    Arith.Specialization.strip_prism _ _ lt, Arith.Specialization.strip_prism _ _ lt,
    Arith.Specialization.strip,Arith.Specialization.strip,
    ← Arith.Place.grow_inf] at hh
  rw [← Arith.Place.grow_le_grow,Arith.Place.grow_bot,min_eq_left lt]
  exact hh

lemma emit {f f' q q'} (hx : D.rel f f') (hy : D.rel q q')
    (nn : 0 ≤ f) (nq : 0 ≤ q) (lt : l ≤ t) {z} (large : t-l ≤ z)
    (cross : ∀ r : Port τ F, r.place = v → ∀ b c, 0 ≤ b → (bc : b < c) →
      (r.look bc.le).sp (f.gt c) ≤ (r.look bc.le).sp (q.gt b)) :
    Tri.sp B S.toHub F v l t (f'.gt z) ≤ Tri.sp B S.toHub F v l t (q'.gt 0) := by
  have g := good.groups trivial trivial e v
  rw [show Tri.sp B S.toHub F v l t = ((B.pal F).spec v).sp l t S.X from rfl]
  apply pool g.1
  intro w
  rw [g.2 w,g.2 w]
  let := good.spec trivial w.val
  let Q := (M.ar k).rooms (M.shift k) w.val (Page W a F)
  have send : Q.prism.send f ≤ Q.prism.send q := by
    apply send_gt _ hx.bounded.1 hy.bounded.1 nq
    intro b c hb bc
    rw [Q.prism_strip,Q.prism_strip,Q.lift_le]
    exact cross ⟨k,e,w.val⟩ w.property b c hb bc
  have h := (s.resonate.prism_bills w.val Q).gap_strip_le hx nn hy.bounded.1 nq
    (hy.gt 0) le_rfl (t-l) (sub_nonneg.mpr lt)
  rw [gap_eq_zero.mpr send,mul_zero,gap_nonpos] at h
  have hh := shift_mono h (le_refl l)
  rw [Prism.shift_strip,Prism.shift_strip,zero_add,sub_add_cancel] at hh
  replace hh := (Prism.strip_mono _ _ _ ((f'.gt_antitone large).trans
    (f'.gt_le_ge _))).trans hh
  rw [Arith.Specialization.strip_prism _ _ lt, Arith.Specialization.strip_prism _ _ lt,
    Arith.Specialization.strip,Arith.Specialization.strip,Arith.Place.grow_le_grow] at hh
  exact hh

end Station.Scene

open DyadRoot

variable {F : GField} {p q : Site}

private lemma twist_pow (v : FinPlace F) (odd : v.p.val ≠ 2)
    (hp : p.Over F) (n : ℕ) :
    twist (v.arFrob ℚ ^ n) p.apple = ((Site.frob v.p)^[n] p).apple := by
  obtain ⟨σ,eq⟩ := F.surjective_proj (v.arFrob ℚ ^ n)
  rw [← eq,twist_apply (Apple.over_site.mpr hp)]
  suffices p.galois σ = (Site.frob v.p)^[n] p by simp [← this]
  cases p with
  | origin => exact (Function.iterate_fixed (f:=Site.frob v.p) rfl n).symm
  | infinity => exact (Function.iterate_fixed (f:=Site.frob v.p) rfl n).symm
  | unit a z =>
    have h := Site.over_unit.mp hp
    have it : ∀ m, (Site.frob v.p)^[m] (.unit a z) = .unit a (z ^ (v.p.val ^ m)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply',ih,Site.frob,pow_succ,pow_mul]
    obtain ⟨m,mem⟩ := exists_mem_grid z
    let x := eval' F z
    have pow : x ^ (2 ^ m : ℕ) = 1 := h.pow_eq_one mem
    have e : x ^ (v.p.val ^ n) = (F.proj σ) • x := by
      apply odd_eq_of_pow_two_pow (n:=m) v odd (h.isUnit.pow _)
      · rw [← smul_pow',pow,smul_one,← pow_mul,pow_mul',pow,one_pow]
      · rw [← Ideal.Quotient.eq,eq,v.mk_arFrob_pow,map_pow]
    rw [Site.galois,it]
    congr 1
    apply eval_injective
    rw [eval_galois,map_pow,← h.emb_eval',← F.emb_proj]
    change F.emb (((F.proj σ • x : 𝓞 F)):F) = _
    rw [← e, ← map_pow]; rfl

private lemma twist_match (v : FinPlace F) (odd : v.p.val ≠ 2)
    (hp : p.Over F) (hq : q.Over F)
    {j} (m : Site.Matched v.p j p q) :
    twist (v.arFrob ℚ ^ j) p.apple = q.apple := by
  unfold Site.Matched at m
  apply_fun Site.apple at m
  rw [← twist_pow v odd hp, ← twist_pow v odd hq] at m
  apply_fun twist ((v.arFrob ℚ ^ (-j).toNat)⁻¹) at m
  rw [← twist_mul (Apple.over_site.mpr hp), ← twist_mul (Apple.over_site.mpr hq),
    inv_mul_cancel,twist_one (Apple.over_site.mpr hq), ← zpow_natCast, ← zpow_natCast,
    ← zpow_neg, ← zpow_add] at m
  rwa [show -(↑(-j).toNat : ℤ) + j.toNat = j by omega] at m

private lemma to_signal {g : ℕ} {τ : PlaceTower} {I J : Band} {u : ℝ}
    (r : Port τ F) (odd : r.place.p.val ≠ 2) (hp : p.Over F) (hq : q.Over F) (hu : 0 < u)
    (m : Tri.Match r.place I J p q u) (i : Fin g) :
    ∃ d, Signal r (Pi.single i u) (min I.lower J.lower * logPrime r.place.p)
      d I J (flag i p.apple) (flag i q.apple) := by
  have lp : logPrime r.place.p = r.log := by rw [r.p_place]; rfl
  rw [lp]
  rcases m with ⟨j,shift,m⟩ | ⟨rfl,m⟩
  · rw [lp] at shift
    refine ⟨_, Signal.symm (.pitch j rfl shift ?_ ?_) (flag_over (Apple.over_site.mpr hp))⟩
    · funext k
      by_cases h : k = i
      · simpa [actual,flag,h,Port.frob] using twist_match r.place odd hp hq m
      · simp [actual,flag,h,zeroMark,twist,Apple.origin,Site.galois]
    · rw [min_comm I.lower,Real.exp_monotone.map_min]
      exact le_rfl
  · rw [lp] at m
    refine ⟨1, .slip i rfl rfl (fun k h => by simp [flag,h]) (by simpa) ?_ ?_⟩
    · simp [flag,m]
    · simp only [flag,Function.update_self,Apple.contact_site,m,Pi.single_eq_same,min_self]
      unfold FBand.lower
      exact le_of_eq (by ring)


private def pile {g τ} (M : Press g τ) (W : Width g) (a : Vec g) (F : GField)
    (I : Band) (P : Mark g) (v : Vec g) (h : ℝ) :=
  Finset.univ.sup (pit M W a (F:=F) · I P v h)

namespace Station.Scene

open ArithmeticGeometry.Langlands

variable {g : ℕ} {τ : PlaceTower} {B : Base} [B.R.Full]
variable {M : Press g τ} {k : ℕ} {W V Z : Width g} {a b d : Vec g}
variable {S : Station B M k W a} {D : ScorePair (Cut M W a F) S.X.Cut}
variable [B.R.Grouping] [Win.RoomAPI]
variable (s : Scene S D) (good : Palettes.Good B.pal Set.univ) (e : F ≤ τ.K k)
variable (v : FinPlace F)
include s good e
variable {l t : ℝ}

omit s good e [B.R.Grouping] [Win.RoomAPI] in
private lemma bank (ss : Scene S D) {β u} (hb : 0 < β) (i : Fin g)
    (hp : p.Over F) (hu : 0 ≤ u) (I h) :
    ∃ x y, D.rel x y ∧ 0 ≤ x ∧
      (∀ z, 0 ≤ z → x.gt z =
        pile M W a F I (flag i p.apple) (Pi.single i u) (h-z/β)) ∧
      (∀ z t, 0 ≤ z → h-z/β = u*t → y.gt z = S.tri I i p u t) := by
  obtain ⟨x,y,r,n,gt⟩ := mate_pool ss.cones (flag_over (i:=i) (Apple.over_site.mpr hp))
    (v:=Pi.single i u) (Pi.single_nonneg.mpr hu) Finset.univ I h
  refine ⟨_,_,r.scale β, ?_, fun z hz => ?_, fun z t hz eq => ?_⟩
  · simpa using Score.scale_mono n β
  · rw [Score.gt_scale _ hb,gt _ (div_nonneg hz hb.le)]; rfl
  · apply (((r.scale β).gt z).eq (ss.triangle hp hu)).mp
    rw [Score.gt_scale _ hb,gt _ (div_nonneg hz hb.le),eq,Finset.sup_univ_eq_iSup]; rfl

lemma matched [ScoutTheory] [BoxBranchAPI] [Issued M]
    {I J : Band} {A : Shape} {i : Fin g} {u y z}
    (hp : Tri.Fits F A W.w I i p u y) (hq : Tri.Fits F A W.w J i q u z)
    (large : 5 ≤ v.p.val) (hr : v.ramIdx ℚ = 1) (m : Tri.Match v I J p q u)
    (lt : l ≤ t)
    (tm : t-l ≤ min I.lower J.lower * ((z-y) * u * logPrime v.p)) :
    Tri.sp B S.toHub F v l t (S.tri I i p u y) ≤
      Tri.sp B S.toHub F v l t (S.tri J i q u z) := by
  let β := min I.lower J.lower * logPrime v.p
  have hb : 0 < β :=
    mul_pos (lt_min (Real.exp_pos _) (Real.exp_pos _))
      (Real.log_pos (by exact_mod_cast v.p.prop.one_lt))
  let fee := (u*z-u*y)*β
  have dur : t-l ≤ fee := tm.trans (by unfold fee β; exact le_of_eq (by ring))
  obtain ⟨x,x',rx,nx,gx,gx'⟩ := bank s hb i hp.over hp.pos.le I (u*z)
  obtain ⟨w,w',rw,nw,gw,gw'⟩ := bank s hb i hq.over hp.pos.le J (u*z)
  rw [← gx' fee y ((sub_nonneg.mpr lt).trans dur)
        (by unfold fee; rw [mul_div_cancel_right₀ _ hb.ne']; ring),
    ← gw' 0 z le_rfl (by simp)]
  apply s.emit good e v rx rw nx nw lt dur

  intro r eq b c bn bc
  subst v
  obtain ⟨_,sig⟩ := to_signal r (by omega) hp.over hq.over hp.pos m i
  have ci : u*z ≤ ceiling W I := by
    simpa [ceiling,sig.len] using below_ceiling hq
  have vv : 0 ≤ (Pi.single i u : Vec g) := Pi.single_nonneg.mpr hp.pos.le
  rw [gx _ (bn.trans bc.le),gw _ bn,pile,pile]
  rw [ceiling_bundle.sp_sup (I:=I) (r.look bc.le) hr]
  · apply Finset.sup_le
    intro d _
    apply (sig.cross (r:=r.look bc.le) (β:=β) (c:=d) (M:=M) (W:=W) (h:=u*z-c/β)
      hr s.pos (flag_over (Apple.over_site.mpr hp.over))
      (flag_over (Apple.over_site.mpr hq.over)) vv (t:=u*z-b/β) _ _ _).trans
    · apply Glass.mono
      exact Finset.le_sup (f:= (pit M W a · J _ _ _)) (Finset.mem_univ _)
    · exact ceiling_fit.mono ((sub_le_self _ (div_nonneg bn hb.le)).trans (below_ceiling hq))
    · exact sub_le_sub_left (div_le_div_of_nonneg_right bc.le hb.le) _
    · change c-b ≤ ((u*z-b/β)-(u*z-c/β))*β
      field_simp
      exact le_of_eq (by ring)
  · exact fun _ _ => (pit_cap vv).trans (rect_mono le_rfl
      ((sub_le_self _ (div_nonneg (bn.trans bc.le) hb.le)).trans ci))

end Station.Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
