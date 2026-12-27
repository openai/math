module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Column
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Convex

/-!
# Movement bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat _root_.Filter Filter Topology Mat
open scoped Classical ENNReal

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}


/-- Wire tariff. -/
def tariff (n : J → ℕ) (d : ℝ) : J → ℝ := fun j => d * Real.log (n j)

theorem tariff_add (n : J → ℕ) (s t) :
    tariff n (s+t) = tariff n s + tariff n t :=
  funext fun _ => add_mul ..

@[simp] theorem tariff_zero (n : J → ℕ) : tariff n 0 = 0 :=
  funext fun _ => zero_mul _

@[simp] theorem tariff_one (d) : tariff (1 : J → ℕ) d = 0 :=
  funext fun _ => by simp [tariff]

theorem tariff_mul {n l : J → ℕ} (hn : ∀ j, 0 < n j) (hl : ∀ j, 0 < l j) (d) :
    tariff (n*l) d = tariff n d + tariff l d := by
  funext j
  simp only [tariff,Pi.mul_apply, Nat.cast_mul, Pi.add_apply]
  rw [Real.log_mul (by exact_mod_cast (hn j).ne') (by exact_mod_cast (hl j).ne'), mul_add]

theorem weight_bound {d : ℝ} (hd : 0 ≤ d) (u : Ultrafilter J)
    {x y : J → WithBot ℝ} {s} (r)
    (h : ∀ j, x j ≤ y j + ↑(r j : ℝ)) :
    weight u d (s+r) x ≤ weight u d s y := by
  rw [← weight_add_real (x:=y) r, add_comm r s]
  exact weight_mono hd <| fun j => (h j).trans_eq (add_comm ..)

namespace Hub

variable (m)


theorem cost_wire (p q : Base) (j) (h : 0 < A.card j) :
    (Deck.leg p A).cost (.leg q A) m.p 1 j = ↑(tariff A.card (dist p q) j) := by
  have : Nonempty (A j) := Fintype.card_pos_iff.mp h
  rw [Deck.cost]
  unfold Deck.tensor Deck.leg
  rw [Deck.pad_full,one_apply]
  unfold tariff
  rw [← m.real_dist j,Shape.card,← Nat.card_eq_fintype_card,← TF.wire]
  rfl

private def ray (p : Base) (t : ℝ) : Base ⊕ Base → Base :=
  Sum.elim id (· + t • p)

private theorem convex (p : Base) (j) (x : Ten (Base ⊕ Base) K)
    {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1) (t : ℝ) :
    (m.p j).real (x.push (ray p (r*t))) ≤
      (1-r) * (m.p j).real (x.push (ray p 0)) + r * (m.p j).real (x.push (ray p t)) := by
  apply (m.real_dist j).convex _ ⟨hr,h⟩
  rintro (q|q)
  · simp [ray,CAT.IsMix]
  · simp only [CAT.IsMix,ray,Sum.elim_inr,dist_add_left,zero_smul,
      dist_zero_left,mul_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    refine ⟨le_rfl,?_⟩
    rw [dist_comm,dist_eq_norm, show t • p - r • t • p = (1-r) • t • p by simp [sub_smul], norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),norm_smul,Real.norm_eq_abs]


private theorem slope (f : ℝ → ℝ) (c b : ℝ)
    (bound : ∀ t : ℝ, 0 < t → f t ≤ b + t*c)
    (cvx : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ t, f (r*t) ≤ (1-r)*f 0 + r*f t) :
    f 1 ≤ f 0 + c := by
  have h : Tendsto (fun r => f 0 + c + r * (b - f 0)) (𝓝[>] 0) (𝓝 (f 0+c)) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi _) tendsto_id).mul_const
      (b - f 0) |>.const_add (f 0 + c) : Tendsto _ (𝓝[>] (0:ℝ)) _)
  apply ge_of_tendsto h
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r ⟨hr,hr'⟩
  calc
    f 1 ≤ (1-r)*f 0 + r*f r⁻¹ := by
      simpa [hr.ne'] using cvx r hr.le hr' r⁻¹
    _ ≤ (1-r)*f 0 + r*(b+r⁻¹*c) := by gcongr; exact bound _ (by positivity)
    _ = _ := by rw [mul_add, mul_inv_cancel_left₀ hr.ne']; ring

variable (F : Deck Base A) (G : Deck Base B)

private theorem coe_real (z : Mat A B K) (j) (hz : z j ≠ 0) :
    ↑((m.p j).real (F.tensor G z j)) = F.cost G m.p z j := by
  have h : F.cost G m.p z j ≠ ⊥ := by simpa
  rw [Deck.cost, Ne, TF.eq_bot_iff, not_not] at h
  exact (m.p j).coe_real h


private theorem bridge (p : Base) (x : Mat A C K) (y : Mat C B K) (j) (h : 0 < C.card j) :
    F.cost (G.atPos p) m.p (x ◆ y) j ≤
      (F.cost (.leg 0 C) m.p x j + (Deck.leg 0 C).cost G m.p y j)
        + ↑(tariff C.card ‖p‖ j) := by
  have h1 := F.cost_mm (.leg 0 C) (G.atPos p) m.p x y j
  have h2 := (Deck.leg 0 C).cost_mm (.leg p C) (G.atPos p) m.p 1 y j
  rw [Pi.add_apply,one_mm,m.cost_wire _ _ j h,dist_zero_left] at h2
  have e := m.cost_atPos (F:=.leg 0 C) (G:=G) p y
  rw [Deck.atPos_leg, zero_add] at e
  rw [e, add_comm] at h2
  rw [add_assoc]
  exact h1.trans (add_le_add le_rfl h2)

private theorem ray_eq (p : Base) (z : Mat A B K) (j) (t) :
    ((F.map Sum.inl).tensor (G.map Sum.inr) z j).push (ray p t) = F.tensor (G.atPos (t • p)) z j := by
  rw [← Deck.tensor_map, Deck.map_map, Deck.map_map]
  rw [show (fun q => ray p t (.inl q)) = id by rfl, Deck.map_id]
  rfl


/-- Movement charged by the through-size, not the full deck. -/
theorem cost_move (p : Base) (x : Mat A C K) (y : Mat C B K) (j) :
    F.cost (G.atPos p) m.p (x ◆ y) j ≤ F.cost G m.p (x ◆ y) j + ↑(tariff C.card ‖p‖ j) := by
  by_cases z : (x ◆ y) j = 0
  · rw [(F.cost_eq_bot _ _ _ _).mpr z]
    exact bot_le
  have hx : x j ≠ 0 := fun g => z (by simp [g])
  have hy : y j ≠ 0 := fun g => z (by simp [g])
  have hn : 0 < C.card j := by
    rw [Shape.card,Fintype.card_pos_iff]
    contrapose! hx
    ext a c; exact isEmptyElim c
  let f (t : ℝ) := (m.p j).real (F.tensor (G.atPos (t • p)) (x ◆ y) j)
  let b := (m.p j).real (F.tensor (.leg 0 C) x j) + (m.p j).real ((Deck.leg 0 C).tensor G y j)
  have hs := slope f (tariff C.card ‖p‖ j) b ?_ ?_
  · rw [← m.coe_real _ _ _ _ z, ← m.coe_real _ _ _ _ z, ← WithBot.coe_add, WithBot.coe_le_coe]
    simpa [f] using hs
  · intro t ht
    rw [show t * tariff C.card ‖p‖ j = tariff C.card ‖t • p‖ j by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]; exact (mul_assoc ..).symm]
    unfold b f
    rw [← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_add, m.coe_real _ _ _ _ z,
      m.coe_real _ _ _ _ hx,m.coe_real _ _ _ _ hy]
    exact m.bridge _ _ _ _ _ _ hn

  · intro r hr h t
    unfold f
    simp_rw [← ray_eq]
    exact m.convex p j _ hr h t

theorem w_move {d : ℝ} (hd : 0 < d) (p : Base) (x : Mat A C K) (y : Mat C B K) {n} :
    m.w d (n + tariff C.card ‖p‖) F (G.atPos p) (x ◆ y) ≤
      m.w d n F G (x ◆ y) :=
  weight_bound hd.le _ _ (m.cost_move F G p x y)

end Hub

namespace Mat

def bend (x : Mat A (B*C) K) : Mat (A*B) C K :=
  fun j => Matrix.of fun a c => x j a.1 (a.2,c)

omit [Field K] in
@[simp] theorem bend_apply (x : Mat A (B*C) K) (j a c) :
    x.bend j a c = x j a.1 (a.2,c) := rfl

theorem bend_mm (x : Mat A (B*C) K) (y : Mat C D K) :
    (x ◆ (1 : Mat B B K) ⍟ y).bend = x.bend ◆ y := by
  ext j a d
  simp only [bend_apply,mm_apply, Matrix.mul_apply]
  change ∑ i : B j × C j, _ = _
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Matrix.one_apply]

end Mat

namespace Deck

variable {P : Type} (F : Deck P A) (G : Deck P B) (H : Deck P C)

theorem pad_bend (x : Mat A (B*C) K) :
    (F.prod G).pad H x.bend = (F.pad (G.prod H) x).bend := by
  ext j a c
  rw [bend_apply]
  rcases a with ⟨a,b⟩
  by_cases h : (a ∈ Set.range (F.code j) ∧ b ∈ Set.range (G.code j)) ∧ c ∈ Set.range (H.code j)


  · obtain ⟨⟨⟨a,rfl⟩,⟨b,rfl⟩⟩,⟨c,rfl⟩⟩ := h
    exact ((F.prod G).pad_apply _ _ j (a,b) c).trans (F.pad_apply (G.prod H) x j a (b,c)).symm
  · trans 0
    · by_contra e
      obtain ⟨⟨i,hi⟩,hc⟩ := (F.prod G).pad_support H e
      exact h ⟨⟨⟨i.1,congrArg Prod.fst hi⟩,⟨i.2,congrArg Prod.snd hi⟩⟩,hc⟩
    · symm; by_contra e
      obtain ⟨ha,⟨i,hi⟩⟩ := F.pad_support _ e
      exact h ⟨⟨ha,⟨i.1,congrArg Prod.fst hi⟩⟩,⟨i.2,congrArg Prod.snd hi⟩⟩

theorem cost_bend (x : Mat A (B*C) K) (p : J → TF P K) :
    (F.prod G).cost H p x.bend = F.cost (G.prod H) p x := by
  funext j
  apply (p j).iso
  refine { toEquiv := Equiv.prodAssoc .., agrees_iff := and_assoc.symm, val_eq := ?_ }
  intro i
  unfold tensor; rw [pad_bend]; rfl

end Deck

namespace Hub

variable (m) (F : Deck Base A) (G : Deck Base B) (H : Deck Base C)

theorem w_bend (d n) (x : Mat A (B*C) K) :
    m.w d n (F.prod G) H x.bend = m.w d n F (G.prod H) x := by
  rw [Market.w,Deck.cost_bend]; rfl

theorem w_move_part {d : ℝ} (hd : 0 < d) (p : Base) (x : Mat A (B*D) K)
    (y : Mat D C K) {n} :
    m.w d (n + tariff D.card ‖p‖) F (G.prod (H.atPos p))
      (x ◆ (1 : Mat B B K) ⍟ y) ≤
    m.w d n F (G.prod H) (x ◆ (1 : Mat B B K) ⍟ y) := by
  rw [← m.w_bend,← m.w_bend _ _ H, bend_mm]
  exact m.w_move _ _ hd ..

theorem w_inlay {F G} (f : ∀ j, A j → C j) (hf : Deck.Inlay F H f)
    (I : Deck Base D) (g : ∀ j, B j → D j) (hg : Deck.Inlay G I g)
    (x : Mat A B K) {d n} :
    m.w d n H I (graph K f ◆ x ◆ (graph K g).tr) = m.w d n F G x := by
  rw [Market.w, Deck.cost_inlay _ hf hg]; rfl


variable {F H} {d : ℝ} {n : J → ℝ}

theorem w_inlay_left {f} (hf : Deck.Inlay F H f) (x : Mat A B K) :
    m.w d n H G (graph K f ◆ x) = m.w d n F G x := by
  rw [Market.w, Deck.cost_inlay_left _ hf]; rfl

theorem w_inlay_right {f} (hf : Deck.Inlay F H f) (x : Mat B A K) :
    m.w d n G H (x ◆ (graph K f).tr) = m.w d n G F x := by
  rw [← m.w_tr,tr_mm,tr_tr,m.w_inlay_left _ hf,m.w_tr]

theorem w_reix_left (e : Reindex A C) (he : Deck.Inlay F H (fun j => e j))
    (x : Mat A B K) :
    m.w d n H G (e.mat K ◆ x) = m.w d n F G x :=
  m.w_inlay_left G he x

theorem w_reix_right (e : Reindex A C) (he : Deck.Inlay F H (fun j => e j))
    (x : Mat B A K) :
    m.w d n G H (x ◆ e.symm.mat K) = m.w d n G F x := by
  rw [← Reindex.tr_mat]; exact m.w_inlay_right G he x

end Hub

namespace Hub
variable (m)

theorem here_inlay (A : Shape J) :
    (m.here A).deck.Inlay (.leg 0 A) (fun _ x => x) := by intro j p a b; simp

theorem here_place_inlay (A : Shape J) (p : Base) :
    ((m.here A).deck.atPos p).Inlay (.leg p A) (fun _ x => x) := by
  simpa [Deck.atPos] using (m.here_inlay A).map (· + p)


theorem w_wire (d) (p q : Base) (h : ∀ j, 0 < A.card j) :
    m.w d (tariff A.card (dist p q)) (.leg p A) (.leg q A) 1 = 1 := by
  rw [Market.w,show (Deck.leg p A).cost (.leg q A) m.p 1 = _ from
    funext (fun j => m.cost_wire p q j (h j)), weight_self]

theorem here_wire {d} (p : Base) (h : ∀ j, 0 < A.card j) :
    m.w d (tariff A.card ‖p‖) (m.here A).deck ((m.here A).deck.atPos p) 1 = 1 := by
  rw [← m.w_inlay _ _ (m.here_inlay A) _ _ (m.here_place_inlay A p)]
  simpa using m.w_wire d 0 p h

end Hub
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
