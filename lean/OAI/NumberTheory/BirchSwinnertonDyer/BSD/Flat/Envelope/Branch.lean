module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Radial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Rotor.Layers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.CapacityAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Euclidean

/-!
# Branching

Put together the twist market, capacity lower bound,
straight lines across pages, and radial zoom.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
open H Real WithLp

abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev More (X : Type) (n : ℕ) := WithLp 2 (X × Eu n)

variable {K X : Type} [Field K] [MetricSpace X] [Zero X]

namespace Branch

structure Directions where
  n : ℕ
  U : Type
  [finite : Fintype U]
  [ne : Nonempty U]
  u : U → Eu n
  norm (i) : ‖u i‖ = 1

attribute [instance] Directions.finite Directions.ne

abbrev scene (d : Directions) : Scene (Fan X) where
  Q := More X d.n
  o := toLp 2 (0,0)
  U := d.U
  fold i p := toLp 2 (p.base, (p.ht:ℝ) • d.u i)

instance : Inhabited Directions :=
  ⟨{ n := 1, U := Unit, u := fun _ => EuclideanSpace.single 0 1, norm := by simp }⟩

lemma fold_dist (d : Directions) (i : d.U) (p q : Fan X) :
    dist ((scene d).fold i p) ((scene d).fold i q) =
      √(dist p.base q.base ^ 2 + ((p.ht:ℝ) - q.ht)^2) := by
  rw [dist_prod]
  simp only [WithLp.fst,WithLp.snd]
  rw [dist_eq_norm,← sub_smul,norm_smul,d.norm,mul_one,Real.norm_eq_abs,sq_abs]

lemma push_tensor {P Q U C J : Type} [Finite U] [Finite C] [Finite J]
    (o : P) (u : U → P) (a : U → C → J → K) (f : P → Q) :
    (Capacity.tensor o u a).push f = Capacity.tensor (f o) (fun i => f (u i)) a := by
  have e : ((Format.leg o C).prod (Format.legs (ι := fun _ => J) u)).map f =
      (Format.leg (f o) C).prod (Format.legs (fun i => f (u i))) := by
    rw [Format.map_prod,Format.map_leg,Format.map_legs]
  exact Ten.of_fmt_eq e _

abbrev test (X K : Type) [Zero X] [Field K] : Ten (Fan X) K :=
  Rotor.ring K Fan.anchor Bool

lemma full {F : TF (Fan X) K} (h : Fan.Straight F)
    (hh : ((6*log 2 : ℝ) : WithBot ℝ) ≤ F (test X K)) : Fan.Full F := by
  have hne : F (test X K) ≠ ⊥ := ((WithBot.bot_lt_coe _).trans_le hh).ne'
  rw [← F.coe_real ((F.ne_bot_iff _).mp hne),WithBot.coe_le_coe,
    test, Rotor.ring,F.real_pi,finsum_eq_sum_of_fintype] at hh
  case ht => exact fun _ => Ten.wire_nz _ _ _
  simp only [TF.real_wire,Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat] at hh
  rw [← Finset.sum_mul] at hh
  have he := le_of_mul_le_mul_right hh log_two_pos
  have eq i : F.dist (Fan.anchor i) (Fan.anchor (i+1)) = 2 := by
    refine (h.anchor_le ..).eq_of_not_lt fun lt => ?_
    have hlt : ∑ i : Fin 3, F.dist (Fan.anchor i) (Fan.anchor (i+1)) <
        ∑ _i : Fin 3, (2:ℝ) :=
      Finset.sum_lt_sum (fun _ _ => h.anchor_le ..) ⟨i, Finset.mem_univ _, lt⟩
    exact (hlt.trans_le ((show _ ≤ (6:ℝ) by norm_num).trans he)).false
  intro i j hij
  rcases (show ∀ a b : Fin 3, a ≠ b → b = a+1 ∨ a = b+1 from by decide) i j hij with rfl|rfl
  · exact eq _
  · rw [F.dist_comm, eq]

variable [NumberField K] [Places K] (hp : ∀ n, Provides K (More X n))

def market (hp : ∀ n, Provides K (More X n)) :
    Market Fan.page (scene (X := X)) (.trivial K) where
  test _ F := F.Realizes ∧ HasBalance False F
  rad p := dist p 0
  witness := ⟨default, hp _⟩
  val h := h.2.triv
  bound {d F} h i p := by
    have ho : (scene (X := X) d).o = (scene d).fold i 0 := by
      change _ = toLp 2 (0, ((0:NNReal):ℝ) • _)
      rw [NNReal.coe_zero,zero_smul]
    rw [h.1,ho,dist_comm,fold_dist,Fan.dist_zero]
    change √(dist p.base 0 ^ 2 + ((p.ht:ℝ) - ((0:NNReal):ℝ))^2) ≤ _
    rw [NNReal.coe_zero,sub_zero]

lemma straight {G} (h : (market hp).rate.Exposed G) : Fan.Straight G := by
  constructor
  · intro i x y a b
    exact (market hp).dist_single h ⟨i,x,a⟩ ⟨i,y,b⟩ rfl fun _ _ hf _ => (hf.1 ..).trans (fold_dist ..)
  · intro i j x
    apply (market hp).dist_zero h
    intro d
    exact ⟨toLp 2 (x,0), fun _ => by simp [scene]⟩

open _root_.Filter Filter Topology

lemma high : ((6*log 2 : ℝ) : WithBot ℝ) ≤ (market hp).rate.price (test X K) := by
  refine (market hp).rate.le_price fun r h => WithBot.coe_le_coe.mpr ?_
  obtain ⟨c,hc,h⟩ := h
  have hl : Tendsto (fun ε => r + (12 * log 2 + c*9)*ε) (𝓝[>] 0) (𝓝 r) := by
    have hz : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hz.const_mul (12 * log 2 + c*9)).const_add r
  refine ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun ε (he : 0 < ε) => ?_)
  obtain ⟨n,_,hn⟩ := capacity ε he
  obtain ⟨F,hf,hb⟩ := hp n
  let e (v : Eu n) : More X n := toLp 2 (0,v)
  have hre : (F.pull e).Realizes := by
    intro x y
    rw [TF.pull_dist,hf,dist_prod]
    simp [e,sqrt_sq dist_nonneg]
  obtain ⟨a⟩ := hn K (F.pull e) ((F.pull_triv _).mpr hb.triv) hre
  let := Fintype.ofFinite a.U
  let := Fintype.ofFinite a.C
  let d : Directions := { n, U := a.U, u := a.u, norm := a.norm }
  have hu i p : (scene d).fold i (Fan.anchor p) = e (a.u i) := by simp [e,d,scene,Fan.anchor]
  exact Rotor.lower (s := scene d) (page := Fan.page) F hb.triv Fan.anchor
    (fun _ => rfl) _ hu a.v he a.L_pos a.logL a.logC a.cardJ
    (by simpa only [TF.pull_apply,push_tensor] using a.high)
    hc (h d F ⟨hf,hb⟩)

include hp

theorem step {dil : ℝ → X → X} (hd : Radial dil) : Provides K (Star X) := by
  obtain ⟨G,hG,hg⟩ := Rate.attaining (market hp).rate_root (test X K)
  have hs := straight hp hG
  have hr := (market hp).rich fun _ _ h => h.2
  have hm := (Fan.radial hd).provides (market hp).rate_root hr
    (fun _ h => (straight hp h).tracks hd)
    hG (hs.realizes (full hs ((high hp).trans hg.ge)))
  exact hm.pull Fan.lift fun x y => by
    change dist (Fan.lift x).point (Fan.lift y).point = _
    simp

end Branch


variable [NumberField K] [Places K]

lemma Provides.by_sq {P Q : Type} [MetricSpace P] [MetricSpace Q] (h : Provides K Q)
    (f : P → Q) (hf : ∀ x y, dist (f x) (f y)^2 = dist x y ^ 2) : Provides K P :=
  h.pull f fun x y => by
    rw [← sqrt_sq dist_nonneg, hf, sqrt_sq dist_nonneg]

variable (K) (B D : Type) [NormedAddCommGroup B] [InnerProductSpace ℝ B] [Fintype D]

lemma space_fin (n : ℕ) : ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E], Provides K (Space E (Fin n)) := by
  induction n with
  | zero =>
    intro E _ _ _
    obtain ⟨F,hf,hr,hh⟩ := exists_flat_height E K
    have he : Provides K E := ⟨F,hr,balance_of_height hf hh⟩
    apply he.by_sq WithLp.fst
    intro x y
    rw [dist_sq_prod,dist_sq_pi]
    simp
  | succ n ih =>
    intro E _ _ _
    have hp m : Provides K (More (Space E (Fin n)) m) := by
      apply (ih (More E m)).by_sq fun x => toLp 2 (toLp 2 (x.fst.fst,x.snd),x.fst.snd)
      intro x y
      simp only [dist_sq_prod,WithLp.fst,WithLp.snd]
      ring
    apply (Branch.step hp space_radial).by_sq fun x =>
      toLp 2 (toLp 2 (x.fst,toLp 2 fun i => x.snd i.succ), x.snd 0)
    intro x y
    simp only [dist_sq_prod, dist_sq_pi, WithLp.fst,WithLp.snd,Fin.sum_univ_succ]
    ring

variable [FiniteDimensional ℝ B]

theorem space : Provides K (Space B D) := by
  let e := (Fintype.equivFin D).symm
  apply (space_fin K (Fintype.card D) B).by_sq fun x =>
    toLp 2 (x.fst,toLp 2 fun i => x.snd (e i))
  intro x y
  rw [dist_sq_prod,dist_sq_prod,dist_sq_pi,dist_sq_pi]
  exact congrArg (dist x.fst y.fst ^ 2 + ·) (e.sum_comp fun i => dist (x.snd i) (y.snd i)^2)

theorem space_pi (I : Type) [Fintype I] :
    Provides K (PiLp 2 fun _ : I => Space B D) := by
  apply (space K (PiLp 2 fun _ : I => B) (I × D)).by_sq fun x =>
    toLp 2 (toLp 2 fun i => (x i).fst, toLp 2 fun j => (x j.1).snd j.2)
  intro x y
  simp only [dist_sq_prod,dist_sq_pi]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
