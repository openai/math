module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Motif.Motif
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Motif.Columns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Wire.Wire

/-! # Orientation motifs exist

Compile geometric comparisons into templates with supply cost bounds.
We reserve finite menus from the two budgets (Columns), spending on
one trunk edge and (for the first stage) getting some additional directions.
We apply Wire.templates controlling costs after lifting, with higher uniform
cost allowed for corrections (and for the exceptional profile). -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim


noncomputable section

open _root_.Filter Filter Wire

/-! Comparing menus on normalized metrics suffices. -/

namespace Motif.Frame

variable {k : ℕ}

section

variable {P D I J S : Type}

theorem some_edge {g : I → Bool → P} (conn : WireConn g)
    {d : P → P → ℝ} (hd : Allowed d) (hn : d ≠ 0) :
    ∃ i, 0 < d (g i false) (g i true) := by
  by_contra! h
  obtain ⟨X,_,_,_,_,p,e⟩ := hd.realize
  have l (i : I) : p (g i false) = p (g i true) := by
    rw [← dist_le_zero, e]; exact h i
  have hc : Connected g (fun _ => true) := fun f hf => conn f (fun i => hf i rfl)
  exact hn (funext fun x => funext fun y => (e x y).symm.trans
    (dist_eq_zero.mpr (hc.same p (fun i _ => l i) x y)))

variable [Fintype D] [Fintype S]

theorem price_scale (f : D → Bool → P) (w) (d : P → P → ℝ) (s : ℝ) :
    price (fun a b => s * d a b) f w = s * price d f w := by
  simp [price, Finset.mul_sum, mul_left_comm s]

theorem compare [Fintype I] [Nonempty J]
    {f : D → Bool → P} {w : D → ℕ} {s : S → Bool → P} {menu : J → S → ℕ}
    {g : I → Bool → P} (conn : WireConn g) {r : I → ℝ} (hr : ∀ i, 0 < r i)
    (h : ∀ d : P → P → ℝ, Allowed d →
      (∀ i, d (g i false) (g i true) ≤ r i) →
      ∀ i, d (g i false) (g i true) = r i →
      ∃ j, price d f w ≤ price d s (menu j))
    (d) (hd : Allowed d) :
    ∃ j, price d f w ≤ price d s (menu j) := by
  by_cases hn : d = 0
  · exact ⟨Classical.ofNonempty,by simp [hn, price]⟩
  obtain ⟨i,hi⟩ := some_edge conn hd hn
  let ratio a := d (g a false) (g a true) / r a
  obtain ⟨b,_,hb⟩ := Finset.univ.exists_max_image ratio ⟨i,Finset.mem_univ _⟩
  have p : 0 < ratio b := (div_pos hi (hr i)).trans_le (hb i (Finset.mem_univ _))
  have pp := inv_pos.mpr p
  obtain ⟨j,hj⟩ := h _ (hd.scale pp.le)
    (fun a => (inv_mul_le_iff₀ p).mpr ((div_le_iff₀ (hr a)).mp (hb a (Finset.mem_univ _)))) b
    ((inv_mul_eq_iff_eq_mul₀ p.ne').mpr (div_mul_cancel₀ _ (hr b).ne').symm)
  rw [price_scale,price_scale] at hj
  exact ⟨j,le_of_mul_le_mul_left hj pp⟩

end

section Budget

variable {I : Type} [DecidableEq I]

def spend (r : I → ℝ) (B : ℝ) (i j : I) : ℕ :=
  if j = i then ⌈B/r i⌉₊ else 0

variable [Fintype I] {r : I → ℝ} (hr : ∀ i, 0 < r i) {B : ℝ}
include hr

theorem obtain_price (d : I → ℝ) {i : I} (h : d i = r i) :
    B ≤ ∑ j, spend r B i j * d j := by
  simp [spend, h]
  exact (div_le_iff₀ (hr i)).mp (Nat.le_ceil _)

variable {F : Frame k}

theorem spend_plus (hc : ∀ i, r i ≤ F.cap) (hB : 0 ≤ B) (i) :
    (∑ j, (spend r B i j + 1 : ℝ) * r j) ≤ B + over F.M I := by
  have c : ∑ j, r j ≤ (Fintype.card I:ℝ)*F.cap := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hc j)
  have a : (⌈B/r i⌉₊:ℝ) * r i ≤ B + F.cap := by
    have h := Nat.ceil_lt_add_one (div_nonneg hB (hr i).le)
    apply (mul_le_mul_of_nonneg_right h.le (hr i).le).trans
    rw [add_mul,div_mul_cancel₀ _ (hr i).ne', one_mul]
    exact add_le_add le_rfl (hc i)
  simp [spend,add_mul,Finset.sum_add_distrib]
  change _ ≤ B + (Fintype.card I + 1:ℝ)*F.cap
  linarith only [a,c]

theorem pay {l : I → ℝ} (hl : ∀ j, l j ≤ r j) (hc : ∀ i, r i ≤ F.cap)
    (hB : 0 ≤ B) {b} (hb : B + over F.M I ≤ b * F.D)
    (w : I → ℕ) {u : ℕ} (i : Fin u → I)
    (hw : ∀ j, w j ≤ ∑ a, (spend r B (i a) j + 1)) :
    ∑ j, w j * l j ≤ b * ((F.D*u : ℕ) : ℝ) := by
  calc
    _ ≤ ∑ j, (∑ a, (spend r B (i a) j+1 : ℝ)) * r j :=
      Finset.sum_le_sum fun j _ =>
        (mul_le_mul_of_nonneg_left (hl j) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hw j) (hr j).le)
    _ ≤ ∑ _a : Fin u, b * (F.D:ℝ) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun a _ => (spend_plus hr hc hB (i a)).trans hb
    _ = _ := by simp; ring

end Budget

/-! ## The menus -/

variable (F : Frame k)

def trunk : Supply₁ k → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem tc : Connected sup₁ (trunk (k:=k)) :=
  fun f h => linkConn f (fun e => h (.inl e) rfl)

theorem pc : Connected (sup₂ (k:=k) (L:=F.L)) (fun _ => true) :=
  fun f h => F.pathConn f (fun e => h e rfl)

def menu₁ (ε : ℝ) (z : Link k × Dir k) : Supply₁ k → ℕ :=
  Sum.elim (spend F.rate (F.tileBudget ε) z.1) (fun i => if i=z.2 then k*F.D else 0)

def menu₂ (p) := spend F.rate' (F.pathBudget p)

variable {ε θ : ℝ}

local instance : Nonempty (Level k) := ⟨center⟩

theorem compare_tile [NeZero k] (h : F.Funded ε θ) :
    ∀ d, Allowed d → ∃ z, price d dem₁ (F.w₁ 1) ≤ price d sup₁ (F.menu₁ ε z) := by
  apply Frame.compare linkConn F.rate_pos
  intro d hd hl e he
  obtain ⟨i,hi⟩ := (show F.TileMetric d from ⟨hd,hl⟩).oriented h.gain
  refine ⟨(e,i),?_⟩
  have v : price d dem₁ (F.w₁ 1) = F.r * (F.D:ℝ) * catSum d + F.D * base d := by
    simp [price,Fintype.sum_sum_type,w₁,dem₁,catSum,base,Finset.mul_sum]
  rw [v,price,Fintype.sum_sum_type]
  have u : F.tileBudget ε ≤ ∑ j, F.menu₁ ε (e,i) (.inl j) *
      d (sup₁ (.inl j) false) (sup₁ (.inl j) true) :=
    obtain_price F.rate_pos (fun j => d (linkLoc j false) (linkLoc j true)) he
  apply le_trans _ (add_le_add u le_rfl)
  simp [menu₁,sup₁]
  unfold tileBudget
  unfold cross at hi
  linarith only [mul_le_mul_of_nonneg_right hi F.Dp.le]

theorem compare_path (h : F.Funded ε θ) (p) :
    ∀ d, Allowed d → ∃ z, price d dem₂ (F.w₂ p 1) ≤ price d sup₂ (F.menu₂ p z) := by
  apply Frame.compare F.pathConn F.rate'_pos
  intro d hd hl e he
  refine ⟨e,le_trans (b := F.pathBudget p) ?_
    (obtain_price F.rate'_pos (fun j => d (sup₂ j false) (sup₂ j true)) he)⟩
  have g : F.PathMetric d := ⟨hd,hl⟩
  rw [price,Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, w₂, dem₂, mul_one, Finset.sum_add_distrib, Nat.cast_mul]
  rw [pathBudget]
  apply add_le_add
  · simp_rw [← Finset.mul_sum]
    have cats : ∑ j, catSum (F.edge d j) ≤ F.L * (4*k*F.M:ℝ) := by
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (g.tile j).cat)
    exact (mul_le_mul_of_nonneg_left cats (by positivity)).trans_eq (by ring)
  · rw [Finset.sum_mul,Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (g.path h.fast i) (by positivity)

/-! ## Lifting both menus -/

def Works (ε : ℝ) (A R u : ℕ) : Prop :=
  (∃ t : F.Tile u, Quality (F.menu₁ ε) trunk F.D A R u t) ∧
  (∀ p, ∃ t : F.Path p u, Quality (F.menu₂ p) (fun _ => true) F.D A R u t)

theorem works [NeZero k] (h : F.Funded ε θ) :
    ∃ A, ∀ᶠ R in atTop, ∀ᶠ u in atTop, F.Works ε A R u := by
  have dt := pw_pos F.D_pow
  have ht := Wire.templates _ tc (F.compare_tile h) dt
  have hp := eventually_all.mpr fun p => Wire.templates _ F.pc (F.compare_path h p) dt
  obtain ⟨A,h₁,h₂⟩ := (ht.and hp).exists
  refine ⟨A,?_⟩
  filter_upwards [h₁,eventually_all.mpr h₂] with R t p
  filter_upwards [t,eventually_all.mpr p] with u x y
  refine ⟨x _ ?_,fun z => y z _ ?_⟩
  · rintro (_|_) <;> apply le_of_eq <;> rw [w₁,w₁] <;> ring
  · rintro ⟨_,_|_⟩ <;> apply le_of_eq <;> rw [w₂,w₂] <;> ring

/-! ## Final choice of C -/

theorem cards (A : ℕ) {s : ℕ} (hs : 0 < s) :
    ∀ᶠ u in atTop, u^A ≤ 2^(F.D*u/s) := by
  have v := (tendsto_pow_const_div_const_pow_of_one_lt (A*s)
    (show (1:ℝ) < 2 by norm_num)).eventually
      (ge_mem_nhds (show (0:ℝ) < (2^s)⁻¹ by positivity))
  filter_upwards [v] with u h
  have g : u^(A*s) * 2^s ≤ 2^u := by
    have t := (le_inv_mul_iff₀' (by positivity)).mp ((div_le_iff₀ (by positivity)).mp h)
    exact_mod_cast t
  apply le_of_pow_le_pow_left₀ hs.ne' (Nat.zero_le _)
  rw [← pow_mul,← pow_mul]
  apply le_of_mul_le_mul_right _ (show (0:ℕ)<2^s by positivity)
  apply g.trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_left _ (pw_pos F.D_pow)).trans (Nat.lt_div_mul_add hs).le)

def Wide (A : ℕ) (I : Type) [Fintype I] : Prop :=
  Fintype.card I * A * F.cap ≤ (F.C : ℝ)

variable {A R u s : ℕ}

section Crude

variable {I : Type} [Fintype I] (h : F.Wide A I)
include h

theorem crude {w : I → ℕ} (hw : ∀ i, w i ≤ A*u) {l : I → ℝ} (hl : ∀ i, l i ≤ F.cap) :
    ∑ i, w i * l i ≤ F.C * ((F.D*u : ℕ) : ℝ) := by
  calc
    _ ≤ ∑ _ : I, ((A*u:ℕ):ℝ) * F.cap := Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (hl i) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hw i) (zero_le_one.trans F.cap_one))
    _ = (Fintype.card I * A * F.cap) * u := by simp; ring
    _ ≤ (F.C : ℝ) * u := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.le_mul_of_pos_left u (pw_pos F.D_pow)) (Nat.cast_nonneg _)

theorem micro {P D J : Type} [Fintype P] [DecidableEq I]
    {menu : J → I → ℕ} {t} {f : D → Bool → P} {g : I → Bool → P} {w} {v : Template f g w}
    (q : Quality menu t F.D A R u v)
    (card : u^A ≤ 2^(F.D*u/s)) :
    F.Micro s R (F.D*u) v := by
  refine ⟨q.size,q.valid,q.card.trans card,q.power,fun j => ?_⟩
  have c := F.crude h (q.width j) (l:=fun _ => 1) (fun _ => F.cap_one)
  simp only [mul_one] at c
  exact_mod_cast c

end Crude

theorem charge {t : Expansion} {j : t.Choice} (hn : t.corr j ≠ none) :
    ∑ b, t.charge j b = t.size := by
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hn
  cases b <;> simp [Expansion.charge,hb]

theorem tile (h : F.Funded ε θ)
    (hs : F.Wide A (Supply₁ k)) (hl : F.Wide A (Link k))
    (card : u^A ≤ 2^(F.D*u/s)) {t : F.Tile u}
    (q : Quality (F.menu₁ ε) trunk F.D A R u t) :
    F.GoodTile s R t := by
  refine ⟨F.micro hs q card, ?_, ?_⟩
  · intro j
    by_cases n : t.corr j = none
    · obtain ⟨f,w⟩ := q.ordinary j n
      apply (Finset.sum_le_sum (fun i _ => w (.inr i))).trans
      rw [Finset.sum_comm]
      simp [plus,menu₁,trunk]
      exact le_of_eq (by ring)
    · simp [fun i => q.trunk j n (.inr i) rfl]
  · intro j
    by_cases n : t.corr j = none
    · obtain ⟨f,w⟩ := q.ordinary j n
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact pay F.rate_pos F.rate_bound F.rate_cap (F.tile_nonneg h.slack) h.tile
        (fun e => (t.move j).width (.inl e)) (fun a => (f a).1) (fun e => w (.inl e))
    · rw [charge n,q.size]
      apply le_add_of_nonneg_of_le (mul_nonneg (Funded.b₁ F h) (by positivity))
      exact F.crude hl (fun e => q.width j (.inl e)) (fun e => (F.rate_bound e).trans (F.rate_cap e))

theorem path (h : F.Funded ε θ)
    (hs : F.Wide A (Supply₂ k F.L))
    (card : u^A ≤ 2^(F.D*u/s)) {p} {t : F.Path p u}
    (q : Quality (F.menu₂ p) (fun _ => true) F.D A R u t) :
    F.GoodPath s R t := by
  refine ⟨F.micro hs q card,fun j => ?_⟩
  have coarse : F.cost₂ (t.move j).width ≤ F.C * ((F.D*u : ℕ) : ℝ) :=
    F.crude hs (q.width j) (fun e => (F.rate'_bound e).trans (F.rate'_cap e))
  have b := h.b₂
  rcases p with _|p
  · rw [_root_.ite_eq_left rfl]
    exact le_add_of_nonneg_of_le (by positivity) coarse
  rw [_root_.ite_eq_right (by simp), add_zero]
  by_cases n : t.corr j = none
  · obtain ⟨f,w⟩ := q.ordinary j n
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact pay F.rate'_pos F.rate'_bound F.rate'_cap (F.path_nonneg _) (h.path p) _ f w
  · rw [charge n,q.size]
    exact le_add_of_nonneg_of_le (by positivity) coarse

theorem ready (h : F.Funded ε θ)
    (w : ∀ᶠ R in atTop, ∀ᶠ u in atTop, F.Works ε A R u)
    (hs : F.Wide A (Supply₁ k)) (hl : F.Wide A (Link k)) (hp : F.Wide A (Supply₂ k F.L)) :
    F.Ready θ := by
  refine ⟨h.combined,fun s hpos => ?_⟩
  filter_upwards [w] with R r
  filter_upwards [r,F.cards A hpos] with u m c
  obtain ⟨⟨t,q⟩,v⟩ := m
  refine ⟨⟨t,F.tile h hs hl c q⟩,fun p => ?_⟩
  obtain ⟨x,good⟩ := v p
  exact ⟨x,F.path h hp c good⟩

end Motif.Frame

namespace MotifImpl
open Motif

public theorem ready {k : ℕ} (hs : Step k) {θ : ℝ} (ht : 0 < θ) :
    ∃ F : Frame k, F.Ready θ := by
  have : NeZero k := ⟨Nat.ne_of_gt hs.pos⟩
  obtain ⟨F,ε,h⟩ := Frame.parameters hs ht
  obtain ⟨A,w⟩ := F.works h
  let b (I : Type) [Fintype I] := Fintype.card I * A * F.cap
  obtain ⟨C,hC⟩ := exists_nat_ge (max (b (Supply₁ k)) (max (b (Link k)) (b (Supply₂ k F.L))))
  obtain ⟨s,r⟩ := max_le_iff.mp hC
  obtain ⟨l,p⟩ := max_le_iff.mp r
  let G := { F with C := C }
  have g : G.Funded ε θ := ⟨h.slack,h.combined,h.fast,h.gain,h.tile,h.path,h.b₂⟩
  -- Changing C does not affect the menus or demands.
  have eqrate : G.rate' = F.rate' := by funext ⟨_,x⟩; cases x <;> rfl
  have eq₂ : G.menu₂ = F.menu₂ := by unfold Frame.menu₂; rw [eqrate]; rfl
  have eqv : G.w₂ = F.w₂ := by funext _ _ ⟨_,x⟩; cases x <;> rfl
  refine ⟨G,G.ready (A:=A) g ?_ s l p⟩
  unfold Frame.Works Frame.Path
  rw [eq₂,eqv]
  exact w

end MotifImpl
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
