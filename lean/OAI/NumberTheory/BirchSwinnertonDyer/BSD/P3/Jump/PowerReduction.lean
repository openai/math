module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Graph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window.Companion

/-! # Reduction and powering preliminaries

We will lift mod p estimates to p^n.

* Neutral operators: commute with operators commuting with distant original consoles.
* Companion reduction in the secondary ultrapower.
* Power-cost estimate.


-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

namespace Window

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    (W : Window p C)

def Neutral (a : End W.room) :=
  ∀ b, (∀ᶠ u in wideMarkers, (W.desk u).Central b) → Commute a b

lemma distant_desk (z) {b} (hb : b ∈ (W.desk z).ring) :
    ∀ᶠ u in wideMarkers, (W.desk u).Central b := by
  filter_upwards [eventually_other z] with u hu using W.pad_separate (by simpa) hb

namespace Neutral

variable {W} {a : End W.room} (h : W.Neutral a)
include h

lemma desk (u) : (W.desk u).Central a :=
  fun _ hb => h _ (W.distant_desk _ hb)

lemma deck (z) : (W.deck z).Central a :=
  fun _ hb => h _ (Eventually.of_forall fun _ => W.pad_separate (by simp) hb)

lemma write {D : Dial p} {z} (m : D.Medium z) (g) :
    Commute a (m.write W g) :=
  h _ (Eventually.of_forall fun u => m.write_desk u g)

lemma factors (z l r) : Pres a (W.factors (aux z) l r) :=
  W.preserves_order _ _ _ (h _ (Eventually.of_forall fun _ => W.res_central _ _ _ (by simp)))

lemma safe : W.Safe (reach a) where
  desk u := (h.desk u).reach
  deck v := (h.deck v).reach
  res v R d := Sends.reach_of_comm (h _ (Eventually.of_forall fun _ =>
    W.res_central _ _ _ (by simp))).symm
  back v u d := Sends.reach_of_comm (h _ (by
    filter_upwards [eventually_other u] with t ht
    exact (W.thread_homog v u).central (by simp [sheet]) (by simpa [sheet] using Ne.symm ht) d)).symm

lemma comm {b} (hb : W.Neutral b) : Commute a b :=
  h _ (Eventually.of_forall hb.desk)

end Neutral


namespace Companion

open Limits

variable {W} {n : ℕ} (c : W.Companion n)

lemma surj : Function.Surjective (ap c.red) := by
  intro y
  have hy : y ∈ (W.tail 0).push c.red := by rw [c.tail_red,c.lo.tail_zero]; exact mem_top _
  obtain ⟨x,_,e⟩ := (mem_push ..).mp hy
  exact ⟨x,e⟩

lemma kernel : kernelSubobject c.red = reach (p : End W.V) := by
  have h := c.tail_exact 0
  rw [W.tail_zero,top_inf_eq] at h
  rw [← h]; exact FM.ext_iff.mpr (by intro; simp [mem_push,reach,mem_imageSubobject])

lemma char : (p : End c.lo.V) = 0 := by
  refine act_ext fun x => ?_
  obtain ⟨y,rfl⟩ := c.surj x
  have hy : (p : End W.V) ❯ y ∈ kernelSubobject c.red :=
    c.kernel.symm ▸ act_mem_reach _ y
  simpa [map_nsmul] using (mem_kernelSubobject ..).mp hy

lemma room_char : (p : End c.lo.room) = 0 := by
  rw [← map_natCast (amp.const c.lo.V),c.char,map_zero]

lemma room_killed (c : W.Companion n) : (p : End W.room)^n = 0 := by
  rw [← map_natCast (amp.const W.V), ← map_pow,c.killed,map_zero]

def drop : W.room ⟶ c.lo.room :=
  amp.hom fun _ => c.red


lemma drop_kernel : kernelSubobject c.drop = reach (p : End W.room) := by
  rw [drop,← amp.cut_kernel,← map_natCast (amp.const W.V)]
  change _ = imageSubobject (amp.hom fun _ => (p : End W.V).coeHom)
  rw [← amp.cut_image]
  simp only [c.kernel,reach]

lemma drop_div {x} (hx : ap c.drop x = 0) :
    ∃ y, (p : End W.room) ❯ y = x :=
  mem_reach.mp (c.drop_kernel ▸ (mem_kernelSubobject ..).mpr hx)

lemma match_pad (t) :
    (W.pad t).Matches (c.lo.pad t) c.drop := by
  intro a I
  rw [pad_rewrite,pad_rewrite,links_square,drop]
  change amp.hom _ ≫ amp.hom _ = amp.hom _ ≫ amp.hom _
  rw [← amp.hom_comp, ← amp.hom_comp]
  exact amp.hom_congr (Eventually.of_forall fun _ => c.repl_red ..)

lemma carries (P : Plane W) : P.Carries c.drop := by
  intro U d x hx
  have h : (P.test U d).push c.drop ≤ (P.base c.lo).test U d :=
    amp.cut_push_le ((P.tracks_sep.has p).mono fun _ ha => c.tube_red ha _)
  exact mem_of_le h ((mem_push ..).mpr ⟨x,hx,rfl⟩)

lemma write {D : Dial p} {z} (m : D.Medium z) (g) :
    Links c.drop (m.write W g) (m.write c.lo g) :=
  m.write_links W (c.match_pad _) (c.carries _) g


lemma drop_const {a b} (h : Links c.red a b) :
    Links c.drop (amp.const W.V a) (amp.const c.lo.V b) := by
  rw [links_square] at h ⊢
  change amp.hom _ ≫ amp.hom _ = amp.hom _ ≫ amp.hom _
  rw [← amp.hom_comp, ← amp.hom_comp]
  exact amp.hom_congr (Eventually.of_forall fun _ => h)

end Companion
end Window

section Cost

variable {C : Type*} [Category* C] [Abelian C] {X : C}
    {n p : ℕ}

lemma pres_power_nat (S : Subobject X) (p i : ℕ) :
    Pres ((p : End X)^i) S := by
  induction i with
  | zero => rw [pow_zero]; exact Sends.le le_rfl
  | succ i ih =>
    rw [pow_succ]
    exact ih.mul (show (p : End X) ∈ stabilizer S from natCast_mem _ _)

/-- If cost is g up to p errors of cost b≥g, the k'th power costs
at most kg+n(b−g). -/
lemma iterated_cost (hp : (p : End X)^n = 0)
    {F : ℝ → Subobject X} (mono : Monotone F)
    (A : End X) {g b} (hle : g ≤ b)
    (step : ∀ ⦃d x⦄, x ∈ F d →
      ∃ y ∈ F (d+g), ∃ z ∈ F (d+b), A ❯ x = y + (p : End X) ❯ z)
    (k : ℕ) (d) : Sends (A^k) (F d) (F (d + k*g + n*(b-g))) := by

  suffices ∀ (i : ℕ), i ≤ n →
      Sends ((p : End X)^i * A^k) (F d) (F (d + k*g + ((n:ℝ)-i)*(b-g))) by
    simpa using this 0 (Nat.zero_le _)
  induction k generalizing d with
  | zero =>
    intro i hi
    rw [pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero]
    refine (pres_power_nat (F d) p i).mono le_rfl
      (mono (le_add_of_nonneg_right (mul_nonneg ?_ (by linarith))))
    exact sub_nonneg.mpr (by exact_mod_cast hi)
  | succ k ih =>
    intro i hi x hx
    rcases hi.eq_or_lt with rfl | hi'
    · simp [hp]
    obtain ⟨y,hy,z,hz,e⟩ := step hx
    rw [pow_succ A, ← mul_assoc,mul_act,e,map_add]
    refine Subobject.add_mem _ ?_ ?_
    · convert ih _ i hi hy using 2
      push_cast; ring
    · rw [← mul_act, mul_assoc, (Nat.cast_commute _ _).symm.eq, ← mul_assoc, ← pow_succ]
      convert ih _ (i+1) hi' hz using 2
      push_cast; ring


/-- Coefficient layer. -/
def layer (X : C) (p i : ℕ) := reach ((p : End X)^i)

lemma layer_zero (X : C) (p) : layer X p 0 = ⊤ :=
  top_unique (FM.le_iff.mpr fun {x} _ => mem_reach.mpr ⟨x,by simp⟩)

lemma layer_killed (hp : (p : End X)^n = 0)
    {i} (hi : n ≤ i) : layer X p i = ⊥ := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [layer,pow_add,hp,zero_mul]
  exact FM.ext_iff.mpr (by intro; simp [mem_reach,eq_comm])

lemma layer_pres (p i) (a : End X) : Pres a (layer X p i) :=
  Sends.reach_of_comm ((Nat.cast_commute p a).symm.pow_right i)

lemma layer_raise {S : Subobject X} (b : End X)
    (hb : ∀ x, b ❯ x ∈ S) (hfix : ∀ x, x ∈ S → b ❯ x = x)
    (a : End X) (ha : ∀ y, y ∈ S → ∃ z, (p : End X) ❯ z = a ❯ y)
    {i x} (hx : x ∈ S) (hl : x ∈ layer X p i) :
    a ❯ x ∈ layer X p (i+1) := by
  obtain ⟨y,rfl⟩ := mem_reach.mp hl
  obtain ⟨z,hz⟩ := ha _ (hb y)
  refine mem_reach.mpr ⟨z, ?_⟩
  rw [pow_succ,mul_act,hz,((Nat.cast_commute p a).pow_left i).acts,
    ((Nat.cast_commute p b).pow_left i).acts,hfix _ hx]

end Cost
namespace Dial

open Topology

/-- Start dials converging to any target speed, avoiding the seed track x. -/
lemma narrowing (p : Nat.Primes) (x : Ori) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ D : Dial p, x.marker ≠ D.t.marker ∧
      D.s = q-e ∧ D.R = q+e ∧ D.δ = e := by
  obtain ⟨t,ne,ht⟩ := ((eventually_other x).and (eventually_wide (4*(p*q)))).exists
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < q/1000 by positivity))]
    with e he he'
  change 0 < e at he
  change e < _ at he'
  refine ⟨⟨t,q-e,q+e,e,by linarith, by linarith, he, by linarith, ?_⟩, ne,rfl,rfl,rfl⟩
  exact le_trans (by gcongr; exact sub_le_self _ he.le) ht

lemma narrow (p : Nat.Primes) (x : Ori) {lo hi q} (hq : (0:ℝ) < q)
    (hl : lo < q) (hu : q < hi) :
    ∃ D : Dial p, x.marker ≠ D.t.marker ∧ D.s < q ∧ q < D.R ∧
      lo < D.gain ∧ D.cost < hi := by
  have : (0:ℝ) < min ((q-lo)/2) ((hi-q)/2) := lt_min (by linarith) (by linarith)
  obtain ⟨e,⟨D,ne,hs,hr,hδ⟩,he⟩ := ((narrowing p x hq).and (Ioo_mem_nhdsGT this)).exists

  rw [lt_min_iff] at he
  exact ⟨D,ne,by linarith,by linarith,by unfold gain; linarith,by unfold cost; linarith⟩

end Dial
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
