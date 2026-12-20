module

public import OAI.NumberTheory.EllipticRank.ANG.Realm
public import OAI.NumberTheory.EllipticRank.ANG.Raw.Pivot
public import OAI.NumberTheory.EllipticRank.ANG.Vertical
public import OAI.NumberTheory.EllipticRank.LEX.Tap

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open LEX.Env Filter

namespace Sound

def LocalHas {c : E.lex.Chart} (b : Booth E.C c.ctx.Ω) (u : Config E.S E.K c.ctx.Ω)
    (s : ℝ) (X : Exact E.Ω) : Prop :=
  ∀ r ∈ X, ANG.Knows b u E.a (r.fn ∘ c.emb) ((E.D * (r.depth - s)) • coord none)

variable {Y : Exact E.Ω}

def shift (E : Studio ι) (s : ℝ) (p : Temp ι) : Face ι :=
  E.D • (p s - vert s s)

lemma shift_vert (s d) : shift E s (vert d) = (E.D * (d-s)) • coord none := by
  rw [shift,vert,vert,mul_smul,sub_smul d s (coord (ι := ι) none)]

def Holds (Y : Exact E.Ω) (x : E.Ω → A) (p : Temp ι) : Prop :=
  ∀ᶠ c in E.lex.charts, ∀ w : ℝ, ∀ᶠ z : ℝ in atTop,
    ∀ b : Booth E.C c.ctx.Ω, b.x = gallery c → ∀ u,
      LocalHas b u (-(2*w)) (c.lead w z + Y) →
        ANG.Knows b u E.a (x ∘ c.emb) (shift E (-(2*w)) p)

lemma move {x : E.Ω → A} {p q : Temp ι} {k : Sector ι}
    (h : Holds Y x p) (t : Typed k x) (le : ∀ d s, s ∈ k → q d (dir s) ≤ p d (dir s)) :
    Holds Y x q := by
  filter_upwards [h,t.hue] with c h e w
  filter_upwards [h w] with z h b he u g
  rw [← he] at e
  apply (h b he u g).move e
  intro s m
  simp only [shift, smul_apply, sub_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le _ s m) _) E.D_pos.le

lemma read {x : E.Ω → A} {p : Temp ι}
    {I : Type} [Finite I] {B : I → Type} (y : ∀ i, E.Ω → B i)
    (h : ∀ i, Holds Y (y i) p)
    (r : ∀ u v, (∀ i, y i u = y i v) → x u = x v) :
    Holds Y x p := by
  filter_upwards [eventually_all.mpr h] with c h w
  filter_upwards [eventually_all.mpr (fun i => h i w)] with z h b he u g
  let := Fintype.ofFinite I
  have f := Offer.sum Finset.univ
    (fun i => ANG.tap E.a (y i ∘ c.emb) (shift E (-(2*w)) p)) (fun _ => 0)
    (fun i _ => h i b he u g)
  rw [Finset.sum_const_zero] at f
  exact f.fetch fun p q j => r _ _ fun i =>
    show (y i ∘ c.emb) p = (y i ∘ c.emb) q from
    Config.holds_sum (Finset.mem_univ i) Config.holds_record j

lemma key (a : E.lex.Key)
    (mem : ∀ᶠ c in E.lex.charts, Spot.key a ∈ c) (d : ℝ → ℝ) :
    Holds Y a.res (fun s => vert (d s) s) := by
  filter_upwards [mem] with c mem w
  filter_upwards [eventually_ge_atTop (d (-(2*w)))] with z le b he u g
  change ANG.Knows _ _ _ _ (shift E (-(2*w)) (vert (d (-(2*w)))))
  rw [shift_vert]
  exact (g (.exact z a.res) (by
    simp only [Test.mem_add, LEX.Env.Chart.lead, Test.mem_sum]
    exact .inl ⟨_,mem,by simp [Spot.lead]⟩)).down
      (mul_le_mul_of_nonneg_left (sub_le_sub_right le _) E.D_pos.le)

def realm (Y : Exact E.Ω) : Realm E where
  Holds := Holds Y
  move := move
  read := read
  key := key
  ground _ := by
    refine .of_forall fun c w => .of_forall fun z b _ u _ => ?_
    rw [shift,sub_self,smul_zero]
    exact Offer.base
  down h le := by
    filter_upwards [h] with c h w
    filter_upwards [h w] with z h b he u g
    have j := h b he u g
    rw [shift_vert] at j ⊢
    exact j.down (mul_le_mul_of_nonneg_left (sub_le_sub_right le _) E.D_pos.le)
  pivot f ne tx ty low high h := by
    filter_upwards [h,tx.hue,ty.hue] with c h m n w
    filter_upwards [h w] with z h b he u g
    rw [← he] at m n
    exact Offer.pivot m n f ne low high (h b he u g)

lemma has (Y : Exact E.Ω) : (realm Y).Has Y := by
  intro r m
  change Holds ..
  refine .of_forall fun c w => .of_forall fun z b _ u g => ?_
  rw [shift_vert]
  exact g r (Test.mem_add.mpr (.inr m))

lemma valid {X : Exact E.Ω} (h : (realm Y).Has X) :
    ∀ᶠ c in E.lex.charts, ∀ w : ℝ, ∀ᶠ z : ℝ in atTop,
      ∀ b : Booth E.C c.ctx.Ω, b.x = gallery c → ∀ u,
        LocalHas b u (-(2*w)) (c.lead w z + Y) → LocalHas b u (-(2*w)) X := by
  classical
  have : Finite {r // r ∈ X} := by
    change Finite {r // r ∈ X.reads}
    simpa using (inferInstance : Finite {r // r ∈ X.reads.toFinset})
  have h' : ∀ r : {r // r ∈ X}, Holds Y r.val.fn (vert r.val.depth) :=
    fun r => h r.val r.property
  filter_upwards [eventually_all.mpr h'] with c h' w
  filter_upwards [eventually_all.mpr (fun i => h' i w)] with z j b he u g r m
  simpa only [shift_vert] using j ⟨r,m⟩ b he u g

lemma localHas_raw {c : E.lex.Chart} (b : Booth E.C c.ctx.Ω)
    (u : Config E.S E.K c.ctx.Ω) (s : ℝ) (X : Exact E.Ω) :
    LocalHas b u s X ↔ ∀ r ∈ (X.dil E.D).pull c.emb,
      ANG.Knows b u E.a r.fn ((r.depth - E.D * s) • coord none) := by
  simp [LocalHas, Test.dil, Read.pull, Read.retime, mul_sub]

lemma compare {c : E.lex.Chart} (s : ℝ) (v : E.lex.Mode) (X Y : Exact E.Ω)
    (h : ∀ b : Booth E.C c.ctx.Ω, b.x = gallery c → ∀ u,
      LocalHas b u s Y → LocalHas b u s X) (T : Test (E.lex.port v) E.Ω) :
    c.q v s (widen (Y+X) + T) ≤ c.q v s (widen Y + T) := by
  apply div_le_div_of_nonneg_right _ E.Z_pos.le
  rw [Test.add_dil,Test.widen_dil,Test.add_dil Y,Test.add_pull,
    Test.widen_pull,Test.add_pull,
    Test.add_dil,Test.widen_dil,Test.add_pull,Test.widen_pull]
  exact vertical c.ctx E.a (E.D * s) v _ _ (fun b he u =>
    (localHas_raw b u s X).mp ∘ h b he u ∘ (localHas_raw b u s Y).mpr) _

private lemma fast_pair {P : ℝ → ℝ → Prop} (h : ∀ w, ∀ᶠ z in atTop, P w z) (n : ℕ) :
    ∀ᶠ κ in fast (n+2), P (κ n) (κ (n+1)) := by
  induction n with
  | zero =>
    rw [fast,eventually_bind]
    refine .of_forall fun w => ?_
    rw [eventually_map,fast,eventually_bind]
    filter_upwards [h w] with z hz
    rw [eventually_map]
    exact .of_forall fun _ => hz
  | succ n ih =>
    rw [show n.succ+2 = (n+2)+1 by rfl, fast,eventually_bind]
    exact .of_forall fun _ => eventually_map.mpr ih

private lemma reorder {F : LEX.Env} {τ : F.Trace} {X Y : Exact F.Ω}
    (c : F.Chart) (κ : Clock) (v : F.Mode)
    (h : ∀ T, c.q v (-(2*τ.w κ))
      (widen (c.lead (τ.w κ) (τ.z κ) + Y + X) + T) ≤
      c.q v (-(2*τ.w κ)) (widen (c.lead (τ.w κ) (τ.z κ) + Y) + T)) (T) :
    τ.bill c v (widen (Y + X) + T) κ ≤ τ.bill c v (widen Y + T) κ := by
  unfold Trace.bill LEX.Env.Chart.inc
  apply add_le_add_left
  apply sub_le_sub_right
  apply sub_le_sub_right
  have swap (z : Test (F.port v) F.Ω) :
      widen (τ.frozen κ) + (z + T) = z + (widen (τ.frozen κ) + T) := add_left_comm ..
  rw [swap (widen (Y+X)),swap (widen Y),
    ← add_assoc _ (widen (Y+X)), ← add_assoc _ (widen Y),
    ← map_add, ← map_add, ← add_assoc _ Y X]
  exact h _

end Sound
open Sound

/-- Soundness. Any angular deduction licenses appending the inferred
vertical taps amidst ordinary reads in LEX. No support preconditions. -/
theorem may {τ : E.lex.Trace} {X Y : Exact E.Ω}
    (h : ∀ R : Realm E, R.Has Y → R.Has X) :
    τ.May X Y := by
  intro v δ d
  filter_upwards [valid (Y := Y) (X := X) (h _ (Sound.has Y))] with c j
  have k : ∀ᶠ κ in τ.far, ∀ b : Booth E.C c.ctx.Ω, b.x = gallery c → ∀ u,
        LocalHas b u (-(2*τ.w κ)) (c.lead (τ.w κ) (τ.z κ) + Y) →
          LocalHas b u (-(2*τ.w κ)) X := fast_pair (P := fun w z =>
            ∀ b : Booth E.C c.ctx.Ω, b.x = gallery c → ∀ u,
              LocalHas b u (-(2*w)) (c.lead w z + Y) → LocalHas b u (-(2*w)) X) j τ.rows.length
  filter_upwards [k] with κ hk T
  apply le_trans _ (le_add_of_nonneg_right d.le)
  exact reorder c κ v (Sound.compare (c := c) (-(2*τ.w κ)) v X (c.lead (τ.w κ) (τ.z κ) + Y) hk) T

end OAI.NumberTheory.EllipticRank.ANG
