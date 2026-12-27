module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.CapacityDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Compact

/-! Shared-index and wire resource. Its powers can be exhausted by the capacity tensors on contracting new parties. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity
open BSD.H

variable {P Q K L M : Type}

open Set Filter Topology
open scoped Classical
variable {n : ℕ}

variable [Field K] {U C J : Type} [Fintype U] [Finite C] [Finite J]

section resource
variable (o : Q) (u : U → Q)

@[instance_reducible] def oldBox (C J : Type) [Finite C] [Finite J] : Box Q :=
  (Box.leg o C).prod (Box.legs u fun _ => J)

def emit (x : C × (U → J)) : U → C × J := fun i => (x.1,x.2 i)

variable (K) in
/-- Shared control diagonal times all the wires, arranged conveniently for
contraction. The new symbol at i contains (control, ith old symbol). -/
@[instance_reducible] def resource (C J : Type) [Finite C] [Finite J] :
    Ten (Q ⊕ U) K :=
  (((oldBox o u C J).push Sum.inl).prod (Box.legs Sum.inr (fun _ => C × J))).tensor
    (fun z => if z.2 = emit z.1 then 1 else 0)

variable (K U) in
@[instance_reducible] def share (C : Type) [Finite C] : Ten (Q ⊕ U) K :=
  ((Box.leg (.inl o) C).prod (Box.legs Sum.inr (fun _ => C))).tensor
    (fun z => if z.2 = (fun _ => z.1) then 1 else 0)

variable (U) in
def hubSet : Finset (Q ⊕ U) := insert (.inl o) (Finset.univ.image Sum.inr)

lemma share_stack :
    Ten.IsStack (hubSet U o) (fun _ : C => 1) (share K U o C) := by
  let B : Box.Blocks (hubSet U o) (fun _ : C => Box.unit _) (share K U o C).toBox := {
    ne := by simp [hubSet]
    on := Format.On.prod (Format.leg_on (by simp [hubSet]) _)
      (Format.legs_on (fun i => by simp [hubSet]))
    emb c := Box.Emb.point (c,fun _ => c)
    disjoint := by
      intro _ _ _ _ x hx h
      simp only [hubSet, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨i, -, rfl⟩
      · exact h.1 rfl
      · exact h.2 i rfl
  }
  refine Ten.IsStack.mk B (fun i _ => _root_.ite_eq_left rfl) ?_
  rintro ⟨i,j⟩ h
  by_cases e : j = fun _ => i
  · subst j; exact ⟨i,(),rfl⟩
  · exact (h (_root_.ite_eq_right e)).elim

lemma agrees_l (q : Q) (x y) :
    (resource K o u C J).fmt.agrees (.inl q) x y ↔
    (o = q → x.1.1 = y.1.1) ∧ ∀ i, u i = q → x.1.2 i = y.1.2 i := by
  simp [resource, oldBox, Box.tensor, Box.prod, Box.leg, Box.legs, Box.push, Box.of]

lemma agrees_r (i : U) (x y) :
    (resource K o u C J).fmt.agrees (.inr i) x y ↔ x.2 i = y.2 i := by
  simp [resource, oldBox, Box.tensor, Box.prod, Box.leg, Box.legs, Box.push, Box.of]

def resourceIso :
    (resource K o u C J).Iso (share K U o C *
      Ten.pi (fun i => Ten.wire K (.inl (u i)) (.inr i) J)) where
  toFun z := ((z.1.1, fun i => (z.2 i).1), fun i => (z.1.2 i, (z.2 i).2))
  invFun z := ((z.1.1, fun i => (z.2 i).1), fun i => (z.1.2 i, (z.2 i).2))
  left_inv _ := rfl
  right_inv _ := rfl
  agrees_iff := by
    intro p x y
    change (((.inl o = p → x.1.1 = y.1.1) ∧
      (∀ i, .inr i = p → (x.2 i).1 = (y.2 i).1)) ∧
      (∀ i, (.inl (u i) = p → x.1.2 i = y.1.2 i) ∧
            (.inr i = p → (x.2 i).2 = (y.2 i).2))) ↔ _
    cases p
    · simp [agrees_l]
    · rw [agrees_r, Prod.ext_iff]
      simp
  val_eq := by
    rintro ⟨⟨c,x⟩,y⟩
    rw [Ten.mul_val, Ten.pi_val, finprod_eq_prod_of_fintype]
    simp_rw [Ten.wire_val]
    simp [share, resource, Box.tensor, Finset.prod_boole]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h,h'⟩
      funext i; exact Prod.ext (congrFun h' i) (h i).symm
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩

theorem resource_price [Nonempty C] [Nonempty J] (G : TF (Q ⊕ U) K) :
    G (resource K o u C J) = ↑(G.width (hubSet U o) * Real.log (Nat.card C) +
      (∑ i, G.dist (.inl (u i)) (.inr i)) * Real.log (Nat.card J)) := by
  rw [G.iso (resourceIso ..), G.mul,
    G.stack_eq (share_stack ..) (Ten.isStack_diag K (by simp [hubSet]) C), G.diag,
    G.pi, finsum_eq_sum_of_fintype, WithBot.coe_add, Finset.sum_mul, WithBot.coe_sum]
  simp_rw [G.wire]

/-- Repackage powers as single larger resources. -/
def powerIso (k : ℕ) :
    (resource K o u (Fin k → C) (Fin k → J)).Iso ((resource K o u C J)^k) where
  toFun z t := ((z.1.1 t,fun i => z.1.2 i t),fun i => ((z.2 i).1 t,(z.2 i).2 t))
  invFun z := (((fun t => (z t).1.1),fun i t => (z t).1.2 i),
    fun i => ((fun t => ((z t).2 i).1), fun t => ((z t).2 i).2))
  left_inv _ := rfl
  right_inv _ := rfl
  agrees_iff := by
    intro p x y
    rw [show ((resource K o u C J)^k).fmt = Format.pi (fun _ : Fin k =>
      (resource K o u C J).fmt) by rfl, Format.pi_agrees]
    cases p with
    | inl q =>
      simp only [agrees_l]
      exact ⟨fun h => ⟨fun e => funext fun t => (h t).1 e,
        fun i e => funext fun t => (h t).2 i e⟩,
        fun h t => ⟨fun e => congrFun (h.1 e) _, fun i e => congrFun (h.2 i e) _⟩⟩
    | inr i =>
      simp only [agrees_r, Prod.ext_iff]
      exact ⟨fun h => ⟨funext fun t => (h t).1, funext fun t => (h t).2⟩,
        fun h t => ⟨congrFun h.1 _, congrFun h.2 _⟩⟩
  val_eq := by
    rintro ⟨x,y⟩
    rw [Ten.pow_val]
    simp [resource, Box.tensor, Finset.prod_boole]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      funext i
      exact Prod.ext (funext fun t => congrArg Prod.fst (congrFun (h t) i))
        (funext fun t => congrArg Prod.snd (congrFun (h t) i))
    · rintro rfl; exact fun _ => rfl

end resource

lemma split_sep (o : Q) {I : Type} (F : Format Q I) (a : I × (U → L) → K)
    (ha : ((F.map Sum.inl).prod (Format.legs Sum.inr)).Sep a) :
    ∃ b : I → K, ∃ v : U → L → K, F.Sep b ∧ ∀ x y,
      a (x,y) = b x * ∏ i, v i (y i) := by
  by_cases h : ∀ z, a z = 0
  · exact ⟨fun _ => 0, fun _ _ => 1, Format.Sep.const _, by simp [h]⟩
  push Not at h
  obtain ⟨⟨x₀,y₀⟩,h₀⟩ := h
  let φ : Q → Q ⊕ U := Sum.inl
  let G := (F.map φ).prod (Format.legs (ι := fun _ => L) Sum.inr)
  let s : Finset (Q ⊕ U) := Finset.univ.image Sum.inr
  have hmix (x y x' y') : G.mix s (x,y) (x',y') = (x',y) := by
    refine (G.eq_mix ?_ ?_).symm
    all_goals rintro (_|_) <;> simp [s,G,φ,F.refl]
  let shot (p) (y) := G.mix {p} (x₀,y) (x₀,y₀)
  let v (i : U) (l : L) := (a (x₀,y₀))⁻¹ * a (shot (.inr i) (fun _ => l))
  refine ⟨fun x => a (x,y₀), v, ?_, ?_⟩
  · have sep : (F.map φ).Sep (fun x => a (x,y₀)) :=
      ha.comp _ fun _ _ _ h => ⟨h,fun _ _ => rfl⟩
    rw [← F.map_id]
    simpa only [Format.map_map, φ, Sum.elim_inl] using sep.map (Sum.elim id (fun _ => o))
  intro x y
  have hcross := ha s (x,y) (x₀,y₀)
  change a (G.mix ..) * a (G.mix ..) = _ at hcross
  rw [hmix,hmix] at hcross
  have hy : a (x₀,y) = a (x₀,y₀) * ∏ i, v i (y i) := by
    rw [ha.factor _ h₀ s (x₀,y)]
    · rw [show s = Finset.univ.image Sum.inr from rfl, Finset.prod_image (by simp [Set.InjOn])]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
      have ee : shot (.inr i) y = shot (.inr i) (fun _ => y i) :=
        G.local_shot _ _ (by simp [G,φ])
      exact congrArg (fun z => (a (x₀,y₀))⁻¹ * a z) ee
    · rintro (_|_) <;> simp [s,F.refl]
  apply mul_right_cancel₀ h₀
  rw [← hcross,hy]
  ring

/-- A restriction with old target is an old restriction fed a common-control tensor. -/
theorem contract (o : Q) (u : U → Q) (X Y : Ten Q K)
    (h : Y.push Sum.inl ≤ X.push Sum.inl * resource K o u C J) :
    ∃ v : U → C → J → K, Y ≤ X * tensor o u v := by
  obtain ⟨k,hk⟩ := h
  let b := oldBox o u C J
  let F := (X.fmt.prod b.fmt).prod Y.fmt
  obtain ⟨a,g,ha,hg⟩ := split_sep (U := U) (L := C × J) o F
      (fun z => k.val (z.1.1.1,(z.1.1.2,z.2)) z.1.2)
      (k.sep.comp
        (F := (F.map Sum.inl).prod (Format.legs (ι := fun _ : U => C × J) Sum.inr))
        (fun z => ((z.1.1.1,(z.1.1.2,z.2)),z.1.2))
        (fun _ _ _ hz => ⟨⟨fun p e => (hz.1 p e).1.1,
          fun p e => (hz.1 p e).1.2, hz.2⟩, fun p e => (hz.1 p e).2⟩))
  let v := fun i c j => g i (c,j)
  refine ⟨v, ⟨fun x y => a (x,y),ha⟩, ?_⟩
  let := Fintype.ofFinite X.I
  let := Fintype.ofFinite b.I
  let := Fintype.ofFinite (U → C × J)
  funext y
  refine Eq.trans ?_ (congrFun hk y)
  change (∑ᶠ z : X.I × b.I, X.val z.1 * (tensor o u v).val z.2 * a (z,y)) =
    ∑ᶠ z : X.I × b.I × (U → C × J),
      X.val z.1 * (resource K o u C J).val z.2 * k.val z y
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  let y₀ : U → C × J := emit z
  rw [Finset.sum_eq_single y₀]
  · have he : k.val (x,z,y₀) y = a ((x,z),y) * (tensor o u v).val z := by
      refine (hg ((x,z),y) _).trans ?_
      exact congrArg (_ * ·) (finprod_eq_prod_of_fintype _).symm
    rw [he, show (resource K o u C J).val (z,y₀) = 1 from _root_.ite_eq_left rfl]
    ring
  · intro t _ ht
    rw [show (resource K o u C J).val (z,t) = 0 from _root_.ite_eq_right ht]
    simp
  · simp

theorem safe {F : TF Q K} (ht : F.Triv) (o : Q) (u : U → Q) (r : ℝ)
    (bound : ∀ k : ℕ, 0 < k → ∀ v : U → (Fin k → C) → (Fin k → J) → K,
      F (tensor o u v) ≤ ↑((k:ℝ)*r))
    (X Y : Ten Q K) (k : ℕ)
    (h : Y.push Sum.inl ≤ X.push Sum.inl * (resource K o u C J)^k) :
    F Y ≤ F X + ↑((k:ℝ)*r) := by
  rcases k.eq_zero_or_pos with rfl|hk
  · have h' := Ten.push_le ((h.trans (Ten.mul_le le_rfl (Ten.Iso.powZero _).le)).trans
      (Ten.Iso.mulOne _).le) (Sum.elim id (fun _ => o))
    rw [Ten.push_push, Ten.push_push,
      show (fun p => Sum.elim id (fun _ : U => o) (.inl p)) = id by rfl,
      Ten.push_id, Ten.push_id] at h'
    simpa using ht.monotone h'
  obtain ⟨v,hv⟩ := contract o u X Y
    (h.trans (Ten.mul_le le_rfl (powerIso o u k).ge))
  exact (ht.monotone hv).trans ((F.mul ..).le.trans (add_le_add le_rfl (bound k hk v)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity
