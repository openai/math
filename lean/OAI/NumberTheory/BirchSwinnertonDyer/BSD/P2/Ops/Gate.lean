module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Quartet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Targets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Riff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Circuit


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
namespace Gauge

open Filter Topology

variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L] (g : Gauge A L)
variable {α : Type*} {f : Filter α}

/-- Approach a finite cut from the outside along a filter. -/
structure Near (f : Filter α) (x : L) (s : α → L) : Prop where
  fin_s (a) : g.fin (s a)
  le (a) : x ≤ s a
  fin : g.fin x
  tends : Tendsto (fun a => g.size (s a)) f (𝓝 (g.size x))

variable {g} {x y : L} {s t : α → L}

lemma Near.inf (h : g.Near f x s) (k : g.Near f y t) :
    g.Near f (x ⊓ y) (fun a => s a ⊓ t a) := by
  refine ⟨fun a => g.fin_down inf_le_left (h.fin_s a),
    fun a => inf_le_inf (h.le a) (k.le a), g.fin_down inf_le_left h.fin, ?_⟩
  have hu := (h.tends.add k.tends).sub_const (g.size (x ⊔ y))
  rw [← g.valuation h.fin k.fin, add_sub_cancel_right] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun a =>
    g.size_mono (inf_le_inf (h.le a) (k.le a)) (g.fin_down inf_le_left (h.fin_s a))) ?_
  intro a
  rw [le_sub_iff_add_le, ← g.valuation (h.fin_s a) (k.fin_s a)]
  exact add_le_add le_rfl (g.size_mono (sup_le_sup (h.le a) (k.le a))
    (g.fin_sup (h.fin_s a) (k.fin_s a)))

lemma Near.sup (h : g.Near f x s) (k : g.Near f y t) :
    g.Near f (x ⊔ y) (fun a => s a ⊔ t a) := by
  refine ⟨fun a => g.fin_sup (h.fin_s a) (k.fin_s a),
    fun a => sup_le_sup (h.le a) (k.le a), g.fin_sup h.fin k.fin, ?_⟩
  have hu := (h.tends.add k.tends).sub (h.inf k).tends
  rw [← g.valuation h.fin k.fin, add_sub_cancel_left] at hu
  refine hu.congr' (Eventually.of_forall fun a => ?_)
  rw [← g.valuation (h.fin_s a) (k.fin_s a), add_sub_cancel_left]

variable {Λ : Type*}

lemma near_eval {x : Λ → L} {s : α → Λ → L} (h : ∀ l, g.Near f (x l) (s · l))
    (t : LatTerm Λ) : g.Near f (t.eval x) (fun a => t.eval (s a)) := by
  induction t with
  | atom i => exact h i
  | inf _ _ ha hb => exact ha.inf hb
  | sup _ _ ha hb => exact ha.sup hb

end Gauge

open Classical

variable {I K : Type} {z : Ribbon} {D : Finset (Coord I K)}
variable {r : ℝ}

lemma Box.on_patch {d : Type} {D : Finset d} {e} : (patch D e).On D := fun _ => patch_off

structure Gate (z : Ribbon) (D : Finset (Coord I K)) (r : ℝ) where
  j : Coord I K
  hj : j ∈ D
  p : Extent z (slotKind j)
  width : 0 < p.width
  small : p ≤ .bar 0 r

namespace Gate
variable (g : Gate z D r)

def price := Box.only g.j g.p.price

def rail₀ := (patch D r).put g.j (seg 0 g.p.width)

def rail (e : ℝ) := g.rail₀ + patch D e

def leaf (e) := Ctx.box (g.rail e) + Ctx.only g.j g.p.center

variable {e e' : ℝ}

@[simp] lemma rail_zero : g.rail 0 = g.rail₀ := by simp [rail]

lemma on_rail : (g.rail e).On D :=
  (Box.on_patch.put g.hj _).add Box.on_patch

lemma leaf_zero : g.leaf 0 = (Ctx.box (patch D r)).put g.j g.p := by
  funext i
  rcases eq_or_ne i g.j with rfl | hi
  · simp [leaf,rail₀,Extent.interval_seg _ _ g.width.le,Extent.center]
  · simp [leaf,rail₀,hi]

lemma rail_mono : Monotone g.rail :=
  fun _ _ h => add_le_add le_rfl (patch_mono h)

lemma rail_le (hr : 0 ≤ r) (he : 0 ≤ e) :
    g.rail e + g.price ≤ patch D (r+e) := by
  rw [rail,add_right_comm,← patch_add_patch hr he]
  refine add_le_add ?_ le_rfl
  intro i
  rcases eq_or_ne i g.j with rfl|hi
  · simp [rail₀,price,g.hj]
    have hw := Extent.width_mono g.small
    rw [Extent.width_bar,sub_zero] at hw
    refine (add_le_add le_rfl (Extent.price_le_std g.small)).trans ?_
    rw [seg_add_seg g.width.le (sub_nonneg.mpr hw),add_sub_cancel,zero_add]
  · simp [rail₀,price,hi]

lemma rail_add (he : 0 ≤ e) (he' : 0 ≤ e') :
    g.rail e + patch D e' = g.rail (e+e') := by
  rw [rail,add_assoc,patch_add_patch he he',rail]

end Gate

abbrev Gates (z : Ribbon) (D : Finset (Coord I K)) (r : ℝ) := LatTerm (Gate z D r)

namespace Dial

variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L] (d : Dial z D A L)

variable {e e' : ℝ} (g : Gate z D r)

def step (g : Gate z D r) (e) := d.read (g.leaf e)

lemma step_push (e) :
    d.step g e = d.push (d.tick g.j g.p) (d.W (g.rail e)) := by
  rw [step,Gate.leaf,← d.read_box,d.push_tick_read g.hj]

lemma step_mono : Monotone (d.step g) := by
  simp only [Monotone,step_push]
  exact fun _ _ h => d.push_mono _ (d.W_mono (g.rail_mono h))

lemma step_size (e) : d.size (d.step g e) = d.density * (g.rail e).volOn D := by
  rw [step_push,d.size_push (d.unit_tick g.hj _) (d.fin_W _),d.size_W]

lemma step_le (hr : 0 ≤ r) (he : 0 ≤ e) :
    d.step g e ≤ d.W (patch D (r+e)) := by
  rw [step_push]
  exact (d.bound_tick g.hj ..).trans (d.W_mono (g.rail_le hr he))

def act (t : Gates z D r) (e : ℝ) := t.eval (fun g => d.step g e)

lemma act_le (hr : 0 ≤ r) (t : Gates z D r) (he : 0 ≤ e) :
    d.act t e ≤ d.W (patch D (r+e)) :=
  Circuit.under _ (fun _ => d.step_le _ hr he) t

lemma act_base (hr : 0 ≤ r) (t : Gates z D r) : d.act t 0 ≤ d.W (patch D r) := by
  simpa using d.act_le hr t le_rfl

open Filter Topology

lemma near_act (t : Gates z D r) :
    d.Near (𝓝[>] 0) (d.act t 0) (fun e => d.act t (e+e)) := by
  refine Gauge.near_eval (fun g => ?_) t
  refine ⟨fun _ => d.fin_read _, fun e => ?_, d.fin_read _, ?_⟩
  · rw [step_push, step_push,Gate.rail_zero]
    exact d.push_mono _ (d.W_mono (le_add_of_nonneg_right patch_nonneg))
  · have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simp only [step_size,Gate.rail_zero]
    exact tendsto_const_nhds.mul (padded_vol _ _ (by simpa using h.add h))

variable {A' L' : Type*} [Ring A'] [Lattice L'] [OrderBot L'] (d' : Dial z D A' L')

/-- Receiver d' reproduces source lengths. -/
def Copies : Prop :=
  ∀ n : ℕ, 0 < n → ∀ t : Gates z D n,
    d'.size (d'.act t 0) = d'.density * d.size (d.act t 0)

lemma copies_of_targets (hd : d.density = 1)
    (h : ∀ n : ℕ, 0 < n → ∀ t : Gates z D n, ∀ e, 0 < e →
      ∃ p : Targets D (patch D (n+e)),
        d.size (d.act t 0) - e ≤ p.gross ∧
        ∀ x, p.Interior x → ∀ η, 0 < η → η ≤ e →
          d'.W (pointBox x + patch D η) ≤ d'.act t (e+e) ⊔
            p.error.sup (fun C => d'.W (C + patch D η))) :
    d.Copies d' := by
  intro n hn t
  let gap (a : Gates z D n) := d'.size (d'.act a 0) - d'.density * d.size (d.act a 0)
  have lower (a) : 0 ≤ gap a := by
    have lim := (d'.near_act a).tends.sub
      (((tendsto_id.mono_left nhdsWithin_le_nhds).const_sub
        (d.size (d.act a 0))).const_mul d'.density)
    rw [sub_zero] at lim
    apply ge_of_tendsto lim
    filter_upwards [eventually_mem_nhdsWithin] with e (he : 0 < e)
    obtain ⟨p, hp, lift⟩ := h n hn a e he
    refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hp d'.density_nonneg).trans ?_)
    exact d'.reach ((d'.near_act a).fin_s e) (by positivity) he p lift

  have pair (a b) (ha : gap a = 0) (hb : gap b = 0) :
      gap (.inf a b) = 0 ∧ gap (.sup a b) = 0 := by
    have hv : gap (.inf a b) + gap (.sup a b) = gap a + gap b := by
      let X := d.act a 0
      let Y := d.act b 0
      let U := d'.act a 0
      let V := d'.act b 0
      change (d'.size (U ⊓ V) - d'.density * d.size (X ⊓ Y)) +
        (d'.size (U ⊔ V) - d'.density * d.size (X ⊔ Y)) =
        (d'.size U - d'.density * d.size X) + (d'.size V - d'.density * d.size Y)
      rw [sub_add_sub_comm, sub_add_sub_comm (d'.size U),
        d'.valuation (d'.near_act a).fin (d'.near_act b).fin,
        ← mul_add,d.valuation (d.near_act a).fin (d.near_act b).fin,mul_add]
    rw [ha,hb,add_zero] at hv
    exact (add_eq_zero_iff_of_nonneg (lower _) (lower _)).mp hv
  refine sub_eq_zero.mp (show gap t = 0 from ?_)
  induction t with
  | atom i =>
    change d'.size (d'.step i 0) - d'.density * d.size (d.step i 0) = 0
    rw [step_size,step_size,hd,one_mul,sub_self]
  | inf _ _ ha hb => exact (pair _ _ ha hb).1
  | sup _ _ ha hb => exact (pair _ _ ha hb).2

/-! ## From copies to full transfer -/

private def Fits (r : ℝ) (x : L) (y : L') : Prop :=
  (x = ⊥ ∧ y = ⊥) ∨ ∃ t : Gates z D r, x = d.act t 0 ∧ y = d'.act t 0

variable {d d'} {x w : L} {y v : L'}

private lemma Fits.inf (h : d.Fits d' r x y) (k : d.Fits d' r w v) :
    d.Fits d' r (x ⊓ w) (y ⊓ v) := by
  rcases h with ⟨rfl,rfl⟩|⟨a,rfl,rfl⟩
  · left; simp
  rcases k with ⟨rfl,rfl⟩|⟨b,rfl,rfl⟩
  · left; simp
  exact .inr ⟨.inf a b,rfl,rfl⟩

private lemma Fits.sup (h : d.Fits d' r x y) (k : d.Fits d' r w v) :
    d.Fits d' r (x ⊔ w) (y ⊔ v) := by
  rcases h with ⟨rfl,rfl⟩|⟨a,rfl,rfl⟩
  · simpa using k
  rcases k with ⟨rfl,rfl⟩|⟨b,rfl,rfl⟩
  · exact .inr ⟨a,sup_bot_eq _,sup_bot_eq _⟩
  exact .inr ⟨.sup a b,rfl,rfl⟩


private lemma fits_leaf (hr : 0 ≤ r)
    (casesD : D.card = 1 ∨ (D.card = 2 ∧ d.Meets ∧ d'.Meets))
    (p : Ctx z I K) (small : ∀ i ∈ D, p i ≤ .bar 0 r) :
    d.Fits d' r (d.read p) (d'.read p) := by
  by_cases mass : ∀ i ∈ D, 0 < (p i).width
  swap
  · push Not at mass
    obtain ⟨i,hi,h⟩ := mass
    exact .inl ⟨d.read_bot hi h,d'.read_bot hi h⟩
  let top := Ctx.box (z:=z) (patch D r)
  let w i := top.put i (p i)
  have slot (i) (hi : i ∈ D) : d.Fits d' r (d.read (w i)) (d'.read (w i)) := by
    let g : Gate z D r := ⟨i,hi,p i,mass i hi,small i hi⟩
    rw [show w i = g.leaf 0 from g.leaf_zero.symm]
    exact .inr ⟨.atom g,rfl,rfl⟩
  rcases casesD with h|⟨h,hd,hd'⟩
  · obtain ⟨i,he⟩ := Finset.card_eq_one.mp h
    have he' : ∀ k ∈ D, p k = w i k := by simp [he,w]
    rw [d.read_congr he',d'.read_congr he']
    exact slot i (by simp [he])
  · obtain ⟨i,j,hne,he⟩ := Finset.card_eq_two.mp h
    have he' : ∀ k ∈ D, p k = (w i ⊓ w j) k := by
      intro k hk
      have sub : p k ≤ top k := by simpa [top,hk, Extent.interval_seg _ _ hr] using small k hk
      simp [he] at hk
      rcases hk with rfl|rfl
      · simp [w,hne,sub]
      · simp [w,hne.symm,sub]
    rw [d.read_congr he',d'.read_congr he', hd, hd']
    exact (slot i (by simp [he])).inf (slot j (by simp [he]))

private lemma raw_fin (t : LatTerm (Ctx z I K)) : d.fin (t.eval d.read) := by
  induction t with
  | atom i => exact d.fin_read i
  | inf _ _ ha _ => exact d.fin_down inf_le_left ha
  | sup _ _ ha hb => exact d.fin_sup ha hb

private lemma raw (hc : d.Copies d') (casesD : D.card = 1 ∨ (D.card = 2 ∧ d.Meets ∧ d'.Meets))
    (t : LatTerm (Ctx z I K)) :
    d'.size (t.eval d'.read) = d'.density * d.size (t.eval d.read) := by
  let q (n : ℕ) : Ctx z I K := fun _ => .bar (n/2) (n/2)
  have small (p : Ctx z I K) :
      ∀ᶠ n in atTop, ∀ i ∈ D, (p + (q n).center) i ≤ .bar 0 n := by
    refine (eventually_all_finset D).mpr fun i _ => ?_
    let l := (p i).lo
    let r := (p i).hi
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (max (-2*l) (2*r)))] with n hn
    simp [q,Extent.center_bar]
    refine (add_le_add (p i).le_bar_self le_rfl).trans ?_
    rw [Extent.bar_add_bar,Extent.bar_le_bar]
    constructor <;> linarith only [max_le_iff.mp hn]

  have fits : ∀ᶠ n : ℕ in atTop,
      d.Fits d' n (d.push (d.spin D (q n)) (t.eval d.read))
        (d'.push (d'.spin D (q n)) (t.eval d'.read)) := by
    induction t with
    | atom p =>
      filter_upwards [small p] with n hn
      simp only [LatTerm.eval,push_read]
      exact fits_leaf (by positivity) casesD _ hn
    | inf a b ha hb =>
      filter_upwards [ha,hb] with n h k
      rw [LatTerm.eval,LatTerm.eval,d.push_inf (d.unit_spin le_rfl _),
        d'.push_inf (d'.unit_spin le_rfl _)]
      exact h.inf k
    | sup a b ha hb =>
      filter_upwards [ha,hb] with n h k
      rw [LatTerm.eval,LatTerm.eval,d.push_sup,d'.push_sup]
      exact h.sup k
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and fits).exists
  rw [← d.size_push (d.unit_spin le_rfl (q n)) (raw_fin t),
    ← d'.size_push (d'.unit_spin le_rfl (q n)) (raw_fin t)]
  rcases h with ⟨h,h'⟩|⟨a,h,h'⟩
  · simp [h,h']
  · rw [h,h',hc n hn]

private lemma unary (hc : d.Copies d') (hs : d.Meets) (h : D.card = 1) : d'.Meets := by
  intro p q
  refine d'.eq_of_size (le_inf (d'.read_mono inf_le_left) (d'.read_mono inf_le_right))
    (d'.fin_down inf_le_left (d'.fin_read _)) ?_
  have h₁ := raw hc (.inl h) (.inf (.atom p) (.atom q))
  have h₂ := raw hc (.inl h) (.atom (p ⊓ q))
  simp only [LatTerm.eval] at h₁ h₂
  rw [h₁,h₂,hs]

lemma Meets.freeze {S} (h : d.Meets) (hs : S ⊆ D) (B) :
    (d.freeze hs B).Meets := by
  intro p q
  rw [read_freeze,read_freeze,read_freeze,← h]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

variable (d') [Fintype I] [Fintype K] (o : Dial (I:=I) (K:=K) z Finset.univ A L)

/-- Gate term length on one or two slots gives meets and full transfer. -/
lemma finish (ho : o.Meets)
    (copies : ∀ S, S.Nonempty → S.card ≤ 2 → ∀ (hs : S ⊆ D) (B),
      (o.freeze (Finset.subset_univ S) (.cube 1)).Copies (d'.freeze hs B)) :
    d'.Meets ∧ d'.Mirrors o := by
  have hmeet : d'.Meets := by
    apply meets_of_unary
    intro j hj B p q
    have hs : ({j} : Finset _) ⊆ D := by simpa
    have hf := unary (copies {j} (by simp) (by simp) hs B) (ho.freeze _ _) (by simp)
    let w := (Ctx.box (z:=z) B).put j
    have fw (t) : d'.read (w t) = (d'.freeze hs B).read (w t) := by
      rw [read_freeze]
      congr 1
      funext i
      rcases eq_or_ne i j with rfl|hne <;> simp [w, *]
    change d'.read (w p) ⊓ d'.read (w q) ≤ d'.read (w (p⊓q))
    rw [fw,fw q,← hf,fw (p⊓q)]
    apply le_of_eq
    congr 1
    funext i
    rcases eq_or_ne i j with rfl|hne <;> simp [w, *]
  refine ⟨hmeet,fun S hs hpos hcard t => ?_⟩
  have he := raw (copies S hpos hcard hs (.cube 1))
    (or_iff_not_imp_left.mpr fun hn =>
      ⟨by have := Finset.card_pos.mpr hpos; omega,ho.freeze _ _,hmeet.freeze _ _⟩)
    t
  rw [funext (d'.read_freeze _ _),funext (o.read_freeze _ _)] at he
  have den : (d'.freeze hs (.cube 1)).density = d'.density := by
    change d'.density * (Box.cube 1).volOn (D \ S) = _
    simp [Box.cube_volOn]
  rw [den] at he
  exact he

end Dial

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
