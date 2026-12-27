module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tagged
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Twist.Level

@[expose] public section
noncomputable section

/-!
Quiet pairs of a ready stock at a finite place. We will reason with agreement
of a signal on every such pair, or congruence at a fixed level. Agreement
has no general persistence rule here: arguments invoking it will be
universal in the descendant. A reveal witness does give persistent agreement.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Stock

open NumberField

variable {F K A B C : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {X : Stock F A} {e : Axis} {v : FPlace F}

structure QuietPair (X : Stock F A) (e : Axis) (v : FPlace F) where
  a : A
  b : A
  left : a ∈ X.values
  right : b ∈ X.values
  same : (X.mic v).Same e a b

def Agree (X : Stock F A) (e : Axis) (v : FPlace F) (x : A → B) : Prop :=
  ∀ u : X.QuietPair e v, x u.a = x u.b

lemma Agree.map {x : A → B} (h : X.Agree e v x) (f : B → C) :
    X.Agree e v (fun a => f (x a)) := fun u => congrArg f (h u)

lemma Agree.congr {x y : A → B} (h : X.Agree e v x) (eq : X.values.EqOn x y) :
    X.Agree e v y :=
  fun u => (eq u.left).symm.trans ((h u).trans (eq u.right))

lemma Agree.pi {x : A → B → C} (h : ∀ i, X.Agree e v (fun a => x a i)) :
    X.Agree e v x := fun u => funext fun i => h i u

lemma Agree.exhaust (h : X.Agree e v id) (hr : X.Ready e) :
    X.entropy e.val = 0 :=
  hr.exhaust v (fun a ha b hb hs => h ⟨a,b,ha,hb,hs⟩)

lemma Also.desc_agree {x : A → B} (ha : (X.map x).Also e.val)
    {Y : Stock F C} {y : C → B} (hc : (X.map x).Continues e (Y.map y)) (v : FPlace F) :
    Y.Agree e v y := by
  classical
  have sh : (Y.map y).Shade e default (Base.plane e.val) := ⟨_,ha.page _,hc⟩
  intro u
  let f b := if b = y u.a then (1:ℤ) else 0
  have quiet : (Y.mic v).Quiet e (f ∘ y) := by
    refine (Listener.quiet_band default).mpr (fun I => ?_)
    have sh' : (Y.map (f ∘ y)).Shade e default (Base.plane e.val) := sh.map f
    rw [sh'.readZ (I.axBound _) I.pos (fun _ h => (Band.mem_cell.mp h).1.le)]
    exact zero_mem _
  by_contra ne
  simpa [f,Ne.symm ne] using u.same _ quiet

lemma Also.cont_agree {x : A → B} (ha : (X.map x).Also e.val)
    {Y : Stock F A} (hc : X.Continues e Y) (v : FPlace F) :
    Y.Agree e v x :=
  ha.desc_agree (hc.map x) v

namespace Ready

variable (r : X.Ready e)
include r

lemma agrees_Z (P : Page) (x : A → ℤ) :
    X.Agree e v x ↔ ∀ I : Band,
      (X.alg v).fontProj P (I.cell e) ((X.mic v).readZ x) ∈ Font.thick v.p (X.alg v) := by
  rw [← Listener.quiet_band,(r.tame v).quiet_iff]
  exact ⟨fun h a ha b hb hs => h ⟨a,b,ha,hb,hs⟩,fun h u => h _ u.left _ u.right u.same⟩

lemma agrees (P : Page) (x : A → 𝓞 K) :
    X.Agree e v x ↔ ∀ I : Band,
      (X.alg v).twistProj P (I.cell e) ((X.mic v).readK x) ∈ Twist.hush v.p K (X.alg v) := by
  let b := RingOfIntegers.basis K
  simp only [Twist.mem_hush _ b,BandAlg.coeff_twistProj,Listener.coeff_readK]
  conv_rhs => rw [forall_comm]
  simp_rw [← r.agrees_Z]
  exact ⟨fun h i => h.map (fun y => b.repr y i), fun h u => b.equivFun.injective (funext fun i => h i u)⟩

lemma agrees_mod (P : Page) (x : A → 𝓞 K) (k : ℕ) :
    (∀ u : X.QuietPair e v, (v.p.val : 𝓞 K)^k ∣ x u.a - x u.b) ↔ ∀ I : Band,
      (X.alg v).twistProj P (I.cell e) ((X.mic v).readK x) ∈ Twist.blot ((v.p.val : _)^k) := by
  let b := RingOfIntegers.basis K
  simp only [Twist.blot_pow b,BandAlg.coeff_twistProj,Listener.coeff_readK]
  conv_rhs => rw [forall_comm]
  simp only [← Listener.muffled_band,(r.tame v).muffled_iff,Int.modEq_iff_dvd]
  constructor
  · intro h i c hc d hd hs
    obtain ⟨y,hy⟩ := h ⟨d,c,hd,hc,hs.symm⟩
    change x d - x c = _ at hy
    refine ⟨b.repr y i,?_⟩
    rw [← Finsupp.sub_apply,← map_sub,hy,← Nat.cast_pow,← nsmul_eq_mul,map_nsmul,
      Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_pow]
  · intro h u
    choose z hz using fun i => h i _ u.right _ u.left u.same.symm
    refine ⟨b.equivFun.symm z,b.equivFun.injective ?_⟩
    rw [map_sub,← Nat.cast_pow,← nsmul_eq_mul,map_nsmul,b.equivFun.apply_symm_apply]
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow]
    exact hz i

/-- An integer signal tagged to order one on a band of ratio greater than p
has constant low digit on quiet pairs over this prime. -/
lemma agrees_octave {g : K →ₐ[ℚ] F} {b : Band} {x : A → ℤ}
    (h : X.Tagged e g b 1 (fun a => x a)) (hb : v.p.val * b.a < b.b)
    (u : X.QuietPair e v) :
    (v.p.val : ℤ) ∣ x u.a - x u.b := by
  suffices m : (X.mic v).Muffled e 1 x by
    simpa only [Int.modEq_iff_dvd,pow_one] using
      (r.tame v).muffled_iff.mp m _ u.right _ u.left u.same.symm
  have one := Ink.p_one_lt v.p
  obtain ⟨a,ha,ha'⟩ := exists_between ((lt_div_iff₀' (zero_lt_one.trans one)).mpr hb)
  let I : Band := ⟨a,v.p.val * a,b.pos.trans ha,
    lt_mul_of_one_lt_left (b.pos.trans ha) one⟩
  have zero := tagged_one_iff.mp h v default I ⟨ha,(lt_div_iff₀' (zero_lt_one.trans one)).mp ha'⟩
  apply (Listener.muffled_shell default I.pos).mpr
  refine Font.mem_blur.mpr ⟨_,Real.log_pos one,(Font.Depth.ghost_zero le_rfl).mp ?_⟩
  rw [BandAlg.ghost_fontProj,zpow_zero,Cell.dilate_one,Listener.ghost_readZ]
  simp at zero
  change Deep _ ((X.alg v).pr.proj _ (I.cell e) _)
  rw [zero]
  exact Deep.zero _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Ready
