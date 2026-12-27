module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard.Number
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Operations

/-!
# Price of numbered powers; pinning a single ratio
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard

open Pulse Mat
open scoped Classical

variable {J K I : Type} [Field K] {m : Hub J K} {r : Pulse m}
  {P Q R P' Q' : Slot} {A B C D : Shape J}
  {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}

open Flat Filter Strip Sheet
open scoped ENNReal Topology

variable {Z : Type} [Fintype I] (g : Stereo m Z) (r : Pulse m) (S : Format Z I)


/-- Literal spectator tensor price integrand. -/
abbrev sample (x : I → Mat A B K) (j : J) : Ten Z K :=
  .of (((Format.leg (g.inc 0) (A j)).prod S).prod (Format.leg (g.inc r.remote) (B j)))
    fun t => x t.1.2 j t.1.1 t.2

theorem play_sample (x : I → Mat A B K) :
    g.play r S x = weight m.u r.d 0 (fun j => g.p j (sample g r S x j)) := by
  rw [g.play_eq,Market.taste,Market.w]
  let f := (Deck.leg (g.inc 0) A).prod (Stereo.shelf S)
  let b := Deck.leg (g.inc r.remote) B
  congr 1
  funext j
  apply (g.p j).iso
  exact { toFun := fun t => t, invFun := fun t => t, agrees_iff := Iff.rfl
          val_eq := fun t => (f.pad_apply b (tray x) j t.1 t.2).symm }

abbrev repeatFmt (n : ℕ) := Format.pi (fun _ : Fin n => S)

private theorem weight_nsmul (x : J → WithBot ℝ) (n : ℕ) :
    weight m.u r.d 0 (fun j => n • x j) = weight m.u r.d 0 x ^ n := by
  refine tendsto_nhds_unique (weight_lim ..)
    ((ENNReal.Tendsto.pow (weight_lim ..)).congr (fun j => ?_))
  simp only [Pi.zero_apply,neg_zero,WithBot.coe_zero,add_zero]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,succ_nsmul,fire_add]

theorem play_repeats (x : I → Mat A B K) (n : ℕ) :
    g.play r (repeatFmt S n) (repeats x n) = g.play r S x ^ n := by
  rw [play_sample,play_sample,← weight_nsmul]
  congr 1; funext j; rw [← TF.pow]
  apply (g.p j).iso
  refine { toFun := fun t i => ((t.1.1 i,t.1.2 i),t.2 i)
           invFun := fun f => ((fun i => (f i).1.1, fun i => (f i).1.2), fun i => (f i).2)
           agrees_iff := ?_, val_eq := ?_ }
  · exact ⟨fun h => ⟨⟨fun e => funext (fun i => (h i).1.1 e),fun i => (h i).1.2⟩,
      fun e => funext (fun i => (h i).2 e)⟩,
      fun h i => ⟨⟨fun e => congrFun (h.1.1 e) i,h.1.2 i⟩,fun e => congrFun (h.2 e) i⟩⟩
  · intro; rw [Ten.pow_val]; rfl

private def orderRows (n : ℕ) (A : Shape J) :
    Reindex (words n A * marker (lanes n)) (marker (lanes n) * words n A) := fun _ =>
  { toFun := fun p => (p.2,p.1 ∘ p.2.symm)
    invFun := fun p => (p.2 ∘ p.1,p.1)
    left_inv := fun _ => Prod.ext (by funext; simp) rfl
    right_inv := fun _ => Prod.ext rfl (by funext; simp) }

private theorem free_order (m : Hub J K) (n : ℕ) (A : Shape J) :
    ((m.here (marker (lanes n))).prod (m.here (words n A))).Free
      (bindTag (lanes n) (m.here (words n A))) ((orderRows n A).mat K) := by
  simpa using (m.free_prod_here ..).mm
    ((m.ok_mat (orderRows n A)).free.mm (m.free_prod_here ..).tr)

variable {r} {x : I → Mat A B K}

omit [Fintype I] in
private theorem shuffle (h : r.Sound (m.here A) (m.here B) x)
    (n : ℕ) (c : Fin n → I) (j : J) (a b) :
    unpin (roll h n) c j a b =
      (1 ⍟ repeats x n c) j (orderRows n A j a) (orderRows n B j b) := by
  obtain ⟨a,e⟩ := a; obtain ⟨b,f⟩ := b
  change straight x n (numbered e f c) j a b = _
  have : (numbered e f c).wire = Equiv.refl _ ↔ e = f := by
    constructor
    · intro h; apply Equiv.ext; intro i
      have t : (numbered e f c).wire i = i := by rw [h]; rfl
      exact f.symm_apply_eq.mp t
    · rintro rfl; simp [numbered]
  simp [straight,this,orderRows,Matrix.one_apply]
  split
  · subst f; simp [repeats,numbered]
    exact Fintype.prod_equiv e _ _ (fun i => by simp)
  · simp

/-- Old normalization on a finite identity. -/
theorem bid_identity (r : Pulse m) (I : Type) [Fintype I] :
    r.bid (m.here (gray I)) (m.here (gray I)) 1 = Fintype.card I := by
  have z := rate_mass (m:=m) (e:=rev r.axis) r.pos (Lot.fits_gray I)
  rw [Lot.size_eq (c:=Fintype.card I) (fun j => (mul_one _).symm),
    Plane.base,rate_span r.pos,tr_one,one_mm] at z
  have e : tariff (1 : Lot J).val r.d = 0 := by
    funext j; unfold tariff; change r.d * Real.log ((1:ℕ):ℝ) = 0; simp
  simpa only [e,bid,remote,ENNReal.ofReal_natCast] using z

private theorem bid_marker (r : Pulse m) (P : Slot) :
    r.bid (m.here (marker P)) (m.here (marker P)) 1 = (Fintype.card P).factorial := by
  unfold marker; rw [bid_identity,Fintype.card_perm]

theorem soundings_roll (hx : r.Sound (m.here A) (m.here B) x)
    (fin : g.play r S x ≠ ∞) (n : ℕ) :
    soundings (P:=lanes n) g (repeatFmt S n) (roll hx n) =
      n.factorial * g.play r S x ^ n := by
  refine (g.perm r (repeatFmt S n) (free_order m n A) (free_order m n B)
    (unpin (roll hx n)) (fun c => 1 ⍟ repeats x n c) (shuffle hx n)).trans ?_
  have h := play_repeats g r S x n
  unfold Stereo.play at h
  rw [g.cross,bid_marker,h]
  · rw [show Fintype.card (lanes n) = n from Fintype.card_fin _]; rfl
  · constructor; rw [bid_marker]; simp
  · rw [h]; exact ENNReal.pow_ne_top fin

private theorem soundings_aux (hx : r.Sound (m.here A) (m.here B) x)
    (fin : g.play r S x ≠ ∞) {c} (h : r.FiniteBid H L c) (n : ℕ) :
    soundings (P:=lanes n) g (repeatFmt S n) (withOld h (roll hx n)) =
      n.factorial * (g.play r S x ^ n * r.bid H L c) := by
  rw [soundings_old,soundings_roll _ _ _ fin]
  · ring
  · rw [soundings_roll _ _ _ fin]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top fin)

/-- Protect one ratio while going to matchings (in each homogeneous degree);
honors old prices, multiplicative on all products, staircase-additive,
triangular lower bounds. -/
theorem protect {y} (hx : r.Sound (m.here A) (m.here B) x)
    (hy : r.Sound (m.here C) (m.here D) y)
    (op : Opens (m.here C) (m.here D) y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (xv : g.play r S x = ENNReal.ofReal a) (yv : g.play r S y ≤ ENNReal.ofReal b) :
    ∃ q : Score r I, q (edge hy).cl ≤ 1 ∧ a/b ≤ q (edge hx).cl := by
  refine score ⟨edge_one hx,edge_one hy,opens_make hy op,by positivity,?_⟩
  have xf : g.play r S x ≠ ∞ := by rw [xv]; simp
  have yf : g.play r S y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top yv
  rintro _ _ _ _ hu hv n bound
  obtain ⟨u⟩ := (show Priced _ _ from hu)
  obtain ⟨v⟩ := (show Priced _ _ from hv)
  have e : (withOld u (roll hx n)).cl ≤ (withOld v (roll hy n)).cl := by
    simpa [mul_comm] using bound
  have k := soundings_mono (P:=lanes n) g (repeatFmt S n) e
  rw [soundings_aux g S hx xf,soundings_aux g S hy yf,xv] at k
  have kw := k.trans (mul_le_mul_right (mul_le_mul_left (pow_le_pow_left' yv n) _) _)
  have kw' := (ENNReal.mul_le_mul_iff_right (by positivity) (by simp)).mp kw
  have cost := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) v.ne) kw'
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (b^n)]
  simpa [ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb.le,val] using cost

/-- Restricting to degree one gives the promised evaluator for pencils. -/
theorem tuner {y} (hx : r.Sound (m.here A) (m.here B) x)
    (hy : r.Sound (m.here C) (m.here D) y)
    (op : Opens (m.here C) (m.here D) y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (xv : g.play r S x = ENNReal.ofReal a) (yv : g.play r S y ≤ ENNReal.ofReal b) :
    ∃ t : r.Tune I,
      a/b ≤ t.price (m.here A) (m.here B) x ∧
      t.price (m.here C) (m.here D) y ≤ 1 := by
  obtain ⟨q,h,k⟩ := protect g S hx hy op ha hb xv yv
  exact ⟨q.tune,by rw [q.tune_price hx]; exact k,by rw [q.tune_price hy]; exact h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard
