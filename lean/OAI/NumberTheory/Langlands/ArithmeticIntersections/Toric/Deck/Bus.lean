module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.SimultaneousDefs
public import OAI.NumberTheory.Langlands.AR.Determinant

/-!
# Pushing cuts

Rank-preserving criterion, local and generic.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

/-! ## General lemmas on subobjects -/

section

variable {C : Ac.{0}} [Abel C] [Measured C] {X Y : C}
  {f : Mor X Y} {A B : Sb X}

lemma rank_push (f : Mor X Y) (A : Sb X) : rk (f.push A) ≤ rk A :=
  (len C).sb_push_le ..

lemma rk_push_add (f : Mor X Y) (A : Sb X) :
    rk (f.push A) + rk (A ⊓ f.ker) = rk A :=
  (len C).sb_push_add ..

def Sharp (f : Mor X Y) (A : Sb X) : Prop := A ⊓ f.ker = ⊥

lemma eq_rank {L : Type*} [Lattice L] [Ranked L] {x y : L} (h : x ≤ y) (e : rk y ≤ rk x) :
    x = y :=
  h.eq_or_lt.resolve_right fun h' => e.not_gt (rk_strictMono h')

lemma Sharp.rk_push (h : Sharp f A) : rk (f.push A) = rk A := by
  have := rk_push_add f A
  rwa [h, Sb.rk_bot, add_zero] at this

lemma sharp_of_rank (h : rk A ≤ rk (f.push A)) : Sharp f A :=
  (eq_rank bot_le (by rw [Sb.rk_bot]; linarith [rk_push_add f A])).symm

omit [Measured C] in
lemma Sharp.mono (h : Sharp f A) (le : B ≤ A) : Sharp f B :=
  bot_unique ((inf_le_inf le le_rfl).trans h.le)

lemma Sharp.restrict {V : Sb Y} (h : Sharp f A) (le : V ≤ f.push A) :
    f.push (A ⊓ f.pull V) = V ∧ rk (A ⊓ f.pull V) = rk V :=
  let e := (f.push_inf_pull A V).trans (inf_eq_right.mpr le)
  ⟨e, (h.mono inf_le_left).rk_push.symm.trans (congrArg rk e)⟩

lemma Sharp.cap (h : Sharp f A) (le : B ≤ A) :
    A ⊓ f.pull (f.push B) = B := by
  refine (eq_rank (le_inf le (f.gc _ _ |>.mp le_rfl)) ?_).symm
  rw [(h.restrict (f.push_mono le)).2, (h.mono le).rk_push]

lemma Sharp.pull_le {A' : Sb X} (h : Sharp f A) (ha : A' ≤ A) (hb : B ≤ A)
    (e : f.push A' ≤ f.push B) : A' ≤ B :=
  (le_inf ha (Mor.push_le_iff.mp e)).trans (h.cap hb).le

lemma Sharp.push_inf {A' : Sb X} (h : Sharp f A) (ha : A' ≤ A) (hb : B ≤ A) :
    f.push (A' ⊓ B) = f.push A' ⊓ f.push B := by
  rw [← f.push_inf_pull]
  have e : A' ⊓ B = A' ⊓ f.pull (f.push B) :=
    calc _ = A' ⊓ (A ⊓ f.pull (f.push B)) := by rw [h.cap hb]
         _ = _ := by rw [← inf_assoc, inf_eq_left.mpr ha]
  rw [e]

omit [Measured C] in
lemma add_push (f g : Mor X Y) (A : Sb X) :
    (f + g).push A ≤ f.push A ⊔ g.push A := by
  intro _ hy
  obtain ⟨x,hx,rfl⟩ := Mor.mem_push.mp hy
  exact Sb.mem_sup.mpr ⟨_,Mor.mem_push.mpr ⟨x,hx,rfl⟩,
    _,Mor.mem_push.mpr ⟨x,hx,rfl⟩, by simp⟩

end

/-! ## Pushing on a press -/

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {X Y Z : (frame g).plan.rows}

lemma send_seq (M : Press g τ) (f : Mor X Y) (g : Mor Y Z) (A : Sb (M.gen X)) :
    (M.gen.map (f ≫ₐ g)).push A = (M.gen.map g).push ((M.gen.map f).push A) := by
  rw [M.gen.map_seq, Mor.seq_push]

namespace Glass

variable (r : Glass τ F)

theorem rk_sp (A : Sb (M.gen X)) :
    rk (r.sp A) = r.dur * rk A :=
  ((M.ar r.n).rk_sp _ _ _ _).trans (by rw [max_eq_left r.dur_nonneg])

theorem mono {A B : Sb (M.gen X)} (h : A ≤ B) : r.sp A ≤ r.sp B :=
  (M.ar r.n).sp_mono _ h _ _

@[simp]
theorem sp_bot : r.sp (⊥ : Sb (M.gen X)) = ⊥ :=
  (M.ar r.n).sp_bot ..

theorem push_le {f : Mor X Y} {A : Sb (M.gen X)} {B : Sb (M.gen Y)}
    (h : (M.gen.map f).push A ≤ B) : (r.seg M f).push (r.sp A) ≤ r.sp B :=
  M.sp_natural _ _ _ h _ _

theorem sp_send {f : Mor X Y} {A : Sb (M.gen X)}
    (h : Sharp (r.seg M f) (r.sp A)) :
    r.sp ((M.gen.map f).push A) = (r.seg M f).push (r.sp A) :=
  (eq_rank (r.push_le le_rfl) (by
    rw [h.rk_push, rk_sp, rk_sp]
    exact mul_le_mul_of_nonneg_left (rank_push ..) r.dur_nonneg)).symm

theorem sharp {f : Mor X Y} {A : Sb (M.gen X)}
    (h : Sharp (r.seg M f) (r.sp A)) (hr : 0 < r.dur) :
    Sharp (M.gen.map f) A := by
  apply sharp_of_rank
  apply le_of_mul_le_mul_left _ hr
  rw [← r.rk_sp, ← r.rk_sp, r.sp_send h, h.rk_push]

lemma seg_seq (M : Press g τ) (f : Mor X Y) (g : Mor Y Z) :
    r.seg M (f ≫ₐ g) = r.seg M f ≫ₐ r.seg M g :=
  ((M.ar r.n).winAt _ _ _).map_seq ..

lemma seg_add (M : Press g τ) (f g : Mor X Y) :
    r.seg M (f + g) = r.seg M f + r.seg M g :=
  ((M.ar r.n).winAt _ _ _).map_add ..

lemma seg_id (M : Press g τ) :
    r.seg M (aid X) = aid _ :=
  ((M.ar r.n).winAt _ _ _).map_aid ..

lemma seg_zero (M : Press g τ) :
    r.seg M (0 : Mor X Y) = 0 :=
  ((M.ar r.n).winAt _ _ _).map_zero ..

lemma gap_sp (A B : Sb (M.gen X)) :
    gap (r.sp A) (r.sp B) ≤ r.dur * gap A B :=
  ((M.ar r.n).gap_sp _ _ _ _ _).trans (by rw [max_eq_left r.dur_nonneg])

open scoped Topology
lemma continuous_sp : Continuous fun A : Sb (M.gen X) => r.sp A := by
  apply LipschitzWith.continuous
  exact LipschitzWith.of_dist_le_mul (K := ⟨_, r.dur_nonneg⟩) fun _ _ =>
    ((M.ar r.n).dist_sp _ _ _ _ _).trans (by rw [max_eq_left r.dur_nonneg]; exact le_rfl)

end Glass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

/-!
## Arrays of identical copies

Cuts filling such a bus. Rank and degree additivity, compatibility with
specialization. We need this for mesh subdivisions.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

variable {C D : Ac.{0}} {X Y : C} {ι : Type}

structure Bus (ι : Type) (X Y : C) where
  leg : ι → Mor X Y
  out : ι → Mor Y X
  same (i) : leg i ≫ₐ out i = aid X
  diff {i j} : i ≠ j → leg i ≫ₐ out j = 0

namespace Bus
variable (b : Bus ι X Y)

def map (F : AF C D) : Bus ι (F X) (F Y) where
  leg i := F.map (b.leg i)
  out i := F.map (b.out i)
  same i := by rw [← F.map_seq, b.same, F.map_aid]
  diff h := by rw [← F.map_seq, b.diff h, F.map_zero]

variable [Abel C] (s : Finset ι) (u v : ι → Sb X)

def fill : Sb Y := s.sup fun i => (b.leg i).push (u i)

lemma leg_le {i} (hi : i ∈ s) : (b.leg i).push (u i) ≤ b.fill s u :=
  Finset.le_sup (f := fun i => (b.leg i).push (u i)) hi

lemma same_push (i) (U : Sb X) : (b.out i).push ((b.leg i).push U) = U := by
  rw [← Mor.seq_push, b.same, Mor.aid_push]

lemma diff_push {i j} (h : i ≠ j) (U : Sb X) :
    (b.out j).push ((b.leg i).push U) = ⊥ := by
  rw [← Mor.seq_push, b.diff h, Mor.zero_push]

lemma out_le (i) : (b.out i).push (b.fill s u) ≤ u i := by
  refine Mor.push_le_iff.mpr (Finset.sup_le fun j _ => Mor.push_le_iff.mp ?_)
  by_cases h : j = i
  · rw [h,b.same_push]
  · rw [b.diff_push h]; exact bot_le

lemma out_eq {i} (hi : i ∈ s) : (b.out i).push (b.fill s u) = u i :=
  le_antisymm (b.out_le ..)
    ((b.same_push i _).ge.trans ((b.out i).push_mono (b.leg_le _ _ hi)))

lemma le_ker {i} (hi : i ∉ s) : b.fill s u ≤ (b.out i).ker := by
  rw [← Mor.pull_bot]
  exact Finset.sup_le fun j hj => Mor.push_le_iff.mp (b.diff_push (ne_of_mem_of_not_mem hj hi) _).le

lemma insert [DecidableEq ι] (i) :
    b.fill (Insert.insert i s) u = (b.leg i).push (u i) ⊔ b.fill s u := by
  rw [fill, Finset.sup_insert]
  rfl

lemma empty : b.fill ∅ u = ⊥ := Finset.sup_empty

lemma member {y : El Y} (hy : y ∈ b.fill s u) (h : ∀ i ∈ s, b.out i y ∈ v i) :
    y ∈ b.fill s v := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => simpa [empty] using hy
  | @insert i s hi ih =>
    rw [b.insert] at *
    obtain ⟨_,hx,q,hq,rfl⟩ := Sb.mem_sup.mp hy
    obtain ⟨p,hp,rfl⟩ := Mor.mem_push.mp hx
    have hi0 : b.out i q = 0 := b.le_ker _ _ hi hq
    refine Sb.mem_sup.mpr ⟨_,Mor.mem_push.mpr ⟨p,?_,rfl⟩,q,ih hq (fun j hj => ?_),rfl⟩
    · specialize h i (Finset.mem_insert_self ..)
      rwa [Mor.map_add, hi0, add_zero, ← Mor.seq_apply, b.same, Mor.aid_apply] at h
    · specialize h j (Finset.mem_insert_of_mem hj)
      rwa [Mor.map_add, ← Mor.seq_apply, b.diff (ne_of_mem_of_not_mem hj hi).symm,
           Mor.zero_apply, zero_add] at h

lemma test {x : Sb Y} (hx : x ≤ b.fill s u) (h : ∀ i ∈ s, (b.out i).push x ≤ v i) :
    x ≤ b.fill s v :=
  fun _ hy => b.member s u v (hx hy) (fun i hi => Mor.push_le_iff.mp (h i hi) hy)

lemma fill_mono (h : ∀ i ∈ s, u i ≤ v i) : b.fill s u ≤ b.fill s v :=
  b.test _ _ _ le_rfl (fun i hi => (b.out_le ..).trans (h i hi))

lemma fill_inf : b.fill s (u ⊓ v) = b.fill s u ⊓ b.fill s v :=
  le_antisymm
    (le_inf (b.fill_mono _ _ _ fun _ _ => inf_le_left) (b.fill_mono _ _ _ fun _ _ => inf_le_right))
    (b.test _ _ _ inf_le_left (fun _ _ =>
      le_inf ((Mor.push_mono _ inf_le_left).trans (b.out_le ..))
             ((Mor.push_mono _ inf_le_right).trans (b.out_le ..))))

lemma fill_sup : b.fill s (u ⊔ v) = b.fill s u ⊔ b.fill s v := by
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    rw [Pi.sup_apply, Mor.push_sup]
    exact sup_le_sup (b.leg_le _ _ hi) (b.leg_le _ _ hi)
  · exact sup_le (b.fill_mono _ _ _ fun _ _ => le_sup_left)
      (b.fill_mono _ _ _ fun _ _ => le_sup_right)

/-- Intersection in slot exactness. -/
lemma cap [DecidableEq ι] {i} (hi : i ∉ s) :
    b.fill (Insert.insert i s) u ⊓ (b.out i).ker = b.fill s u := by
  rw [b.insert]
  refine le_antisymm ?_ (le_inf le_sup_right (b.le_ker _ _ hi))
  intro y hy
  obtain ⟨hy,ey⟩ := Sb.mem_inf.mp hy
  change b.out i y = 0 at ey
  obtain ⟨_,hx,q,hq,rfl⟩ := Sb.mem_sup.mp hy
  obtain ⟨p,hp,rfl⟩ := Mor.mem_push.mp hx
  have hi0 : b.out i q = 0 := b.le_ker _ _ hi hq
  rw [Mor.map_add, hi0, add_zero, ← Mor.seq_apply, b.same, Mor.aid_apply] at ey
  rwa [ey,Mor.map_zero,zero_add]

lemma leg_pull {i} (hi : i ∉ s) : (b.leg i).pull (b.fill s u) = ⊥ := by
  refine bot_unique fun y hy => ?_
  have e : b.out i (b.leg i y) = 0 := b.le_ker _ _ hi (Mor.mem_pull.mp hy)
  rw [← Mor.seq_apply,b.same,Mor.aid_apply] at e
  simp [e]

variable [Measured C]

lemma rank_fill : rk (b.fill s u) = ∑ i ∈ s, rk (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [b.empty, Sb.rk_bot]
  | @insert i s hi ih =>
    rw [← rk_push_add (b.out i), b.cap _ _ hi, b.out_eq _ _ (Finset.mem_insert_self ..),
      ih, Finset.sum_insert hi]

lemma rdist_fill : rdist (b.fill s u) (b.fill s v) = ∑ i ∈ s, rdist (u i) (v i) := by
  simp [rdist_eq, ← b.fill_sup, ← b.fill_inf, b.rank_fill, Finset.sum_sub_distrib]

omit [Measured C] in
lemma of_full (h : b.fill s (fun _ => ⊤) = ⊤)
    (x : Sb Y) (e : ∀ i ∈ s, (b.leg i).push ((b.out i).push x) ≤ x) :
    x = b.fill s (fun i => (b.out i).push x) :=
  le_antisymm
    (b.test _ _ _ (le_top.trans h.ge) fun _ _ => le_rfl)
    (Finset.sup_le e)

end Bus

section

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {X Y : (frame g).plan.rows} (b : Bus ι X Y)
variable (M : Press g τ) (s : Finset ι) (u : ι → Sb (M.gen X))

lemma Bus.d_fill :
    M.d Y ((b.map M.gen).fill s u) = ∑ i ∈ s, M.d X (u i) := by
  classical
  let a := b.map M.gen
  change M.d Y (a.fill s u) = _
  induction s using Finset.induction_on with
  | empty => simp [a.empty,M.d_bot]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    apply le_antisymm
    · have h := (M.ar 0).d_push (b.out i) (a.fill (Insert.insert i s) u)
      change M.d _ _ ≤ M.d _ ((a.out i).push _) + M.d _ (_ ⊓ (a.out i).ker) at h
      rwa [a.out_eq _ _ (Finset.mem_insert_self ..), a.cap _ _ hi] at h
    · have h := (M.ar 0).d_map (b.leg i) (u i) (a.fill s u)
      change M.d _ _ + M.d _ _ ≤ M.d _ ((a.leg i).push _ ⊔ _) +
        M.d _ (_ ⊓ (a.leg i).pull _) at h
      rwa [a.leg_pull _ _ hi, inf_bot_eq, M.d_bot, add_zero, ← a.insert] at h

abbrev Glass.spec (r : Glass τ F) (M : Press g τ) :=
  (M.ar r.n).winAt r.v r.l r.u

lemma Bus.sp_fill (r : Glass τ F) :
    r.sp ((b.map M.gen).fill s u) = (b.map (r.spec M)).fill s (fun i => r.sp (u i)) := by
  symm
  apply eq_rank
  · exact Finset.sup_le fun _ hi => r.push_le ((b.map M.gen).leg_le s u hi)
  · rw [r.rk_sp, rank_fill, rank_fill, Finset.mul_sum]
    simp_rw [r.rk_sp]
    exact le_rfl

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

/-!
## Real fees
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} (M : Press g τ)
variable {X Y : (frame g).plan.rows}

def Paid (A : Sb (M.gen X)) : Prop := M.d X A ≠ ⊥

def fee (A : Sb (M.gen X)) : ℝ := -(M.d X A).toReal

lemma d_ne_top (A : Sb (M.gen X)) : M.d X A ≠ ⊤ :=
  (M.ar 0).d_ne_top _ _

variable {M} {A B : Sb (M.gen X)}

lemma Paid.eq (h : Paid M A) : M.d X A = ↑(-fee M A) := by
  rw [fee, neg_neg, EReal.coe_toReal (d_ne_top _ _) h]

lemma Paid.h (h : Paid M A) : M.h A = ↑(fee M A) := by
  rw [First.Engine.h, h.eq, EReal.coe_neg, neg_neg]

lemma fee_nonneg : 0 ≤ fee M A :=
  neg_nonneg.mpr <| EReal.toReal_nonpos ((M.flat 0).d_nonpos _ _)

lemma paid_le {r : ℝ} : M.h A ≤ ↑r ↔ Paid M A ∧ fee M A ≤ r := by
  constructor
  · intro h
    have p : Paid M A := fun e => by simp [Engine.h,e] at h
    exact ⟨p,by rwa [p.h,EReal.coe_le_coe_iff] at h⟩
  · rintro ⟨p,h⟩
    rwa [p.h,EReal.coe_le_coe_iff]

@[simp] lemma paid_bot : Paid M (⊥ : Sb (M.gen X)) := by
  simp [Paid,M.d_bot]

@[simp] lemma fee_bot : fee M (⊥ : Sb (M.gen X)) = 0 := by simp [fee,M.d_bot]

lemma Paid.push (p : Paid M A) (f : Mor X Y) :
    Paid M ((M.gen.map f).push A) :=
  (M.ar 0).d_push_ne_bot f p

lemma fee_push_delta (f : Mor X Y) (p : Paid M A) (q : Paid M B) (le : B ≤ A)
    (e : Sharp (M.gen.map f) A) :
    fee M ((M.gen.map f).push A) - fee M ((M.gen.map f).push B) ≤ fee M A - fee M B := by
  let T := M.gen.map f
  have h := (M.ar 0).d_map f A (T.push B)
  change M.d _ _ + M.d _ _ ≤ M.d _ (T.push A ⊔ T.push B) + M.d _ (A ⊓ T.pull (T.push B)) at h
  rw [sup_eq_left.mpr (T.push_mono le), e.cap le, p.eq, q.eq,
    (p.push f).eq, (q.push f).eq,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  linarith

lemma fee_push (f : Mor X Y) (p : Paid M A) (e : Sharp (M.gen.map f) A) :
    fee M ((M.gen.map f).push A) ≤ fee M A := by
  simpa using fee_push_delta f p paid_bot bot_le e

lemma Bus.fee_fill {ι : Type} (b : Bus ι X Y) (s : Finset ι) (u : ι → Sb (M.gen X))
    (p : ∀ i ∈ s, Paid M (u i)) :
    Paid M ((b.map M.gen).fill s u) ∧ fee M ((b.map M.gen).fill s u) = ∑ i ∈ s, fee M (u i) := by
  have h : (∑ i ∈ s, M.d X (u i)) = ↑(-∑ i ∈ s, fee M (u i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, neg_add, EReal.coe_add,
        ih (fun j hj => p j (Finset.mem_insert_of_mem hj)), (p i (Finset.mem_insert_self ..)).eq]
  rw [← b.d_fill M] at h
  simp [Paid,fee,h]

open Filter Topology

lemma high {r : ℝ} (h : (r : EReal) < M.h A) :
    ∀ᶠ B in 𝓝 A, (r : EReal) < M.h B := by
  rw [Engine.h, EReal.lt_neg_comm, ← EReal.coe_neg] at h
  obtain ⟨ε,hε,e⟩ := M.d_usc _ _ _ h
  refine Metric.eventually_nhds_iff.mpr ⟨ε,hε,?_⟩
  intro B hB
  rw [dist_comm,Sb.dist_eq] at hB
  rw [Engine.h,EReal.lt_neg_comm,← EReal.coe_neg]
  exact e B hB

lemma paid_bound {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → Sb (M.gen X)}
    {b : ι → ℝ} {r : ℝ} (hx : Tendsto x l (𝓝 A)) (hr : Tendsto b l (𝓝 r))
    (e : ∀ᶠ i in l, Paid M (x i) ∧ fee M (x i) ≤ b i) :
    Paid M A ∧ fee M A ≤ r := by
  rw [← paid_le]
  by_contra! h
  obtain ⟨s,g,f⟩ := EReal.exists_between_coe_real h
  obtain ⟨i,h₁,h₂,h₃⟩ := ((hx.eventually (high f)).and (e.and
    (hr.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mp g))))).exists
  exact h₁.not_ge ((paid_le.mpr h₂).trans (EReal.coe_le_coe_iff.mpr (le_of_lt h₃)))

lemma high_fee {r : ℝ} (p : Paid M A) (h : r < fee M A) :
    ∀ᶠ B in 𝓝 A, Paid M B → r < fee M B :=
  (high (A := A) (r := r) (by rwa [p.h,EReal.coe_lt_coe_iff])).mono fun _ h q => by
    rwa [q.h,EReal.coe_lt_coe_iff] at h

/-- On a compact family, any nearby cut pays the same fee from below, up to
a small error, plus a Lipschitz error. -/
lemma compact_minorant {α : Type} [TopologicalSpace α] {s : Set α}
    {x : α → Sb (M.gen X)}
    (hs : IsCompact s) (hx : ContinuousOn x s)
    (hf : ContinuousOn (fun t => fee M (x t)) s) (p : ∀ t ∈ s, Paid M (x t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ t ∈ s, ∀ A, Paid M A →
      fee M (x t) ≤ fee M A + ε + K * dist (x t) A := by
  refine hs.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, fun _ h => h.elim⟩
  · rintro _ _ le ⟨K,hK⟩
    exact ⟨K,fun _ h => hK _ (le h)⟩
  · rintro _ _ ⟨K,hK⟩ ⟨L,hL⟩
    refine ⟨max K L, ?_⟩
    rintro t (h|h) A q
    · exact (hK t h A q).trans (by gcongr; exact le_max_left ..)
    · exact (hL t h A q).trans (by gcongr; exact le_max_right ..)
  intro t ht
  obtain ⟨r,hr,e⟩ := Metric.eventually_nhds_iff.mp
    (high_fee (p t ht) (show fee M (x t)-ε/2 < _ by linarith))
  have e₁ := (hx t ht).eventually (Metric.ball_mem_nhds _ (half_pos hr))
  have e₂ := (hf t ht).eventually
    (gt_mem_nhds (show _ < fee M (x t)+ε/2 by dsimp; linarith))
  let K := fee M (x t) / (r/2)
  have nn : 0 ≤ K := div_nonneg fee_nonneg (half_pos hr).le
  refine ⟨_,e₁.and e₂,K,?_⟩
  rintro y ⟨d,g⟩ A q
  change dist (x y) (x t) < r/2 at d
  change fee M (x y) < fee M (x t) + ε/2 at g
  rcases lt_or_ge (dist (x y) A) (r/2) with d'|d'
  · have := e (show dist A (x t) < r by
      rw [dist_comm] at d'
      linarith [dist_triangle A (x y) (x t)]) q
    exact le_trans (by linarith) (le_add_of_nonneg_right (mul_nonneg nn dist_nonneg))
  · have : fee M (x t) ≤ K * dist (x y) A :=
      (div_mul_cancel₀ _ (half_pos hr).ne').ge.trans (mul_le_mul_of_nonneg_left d' nn)
    linarith [fee_nonneg (A := A)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
