module
public import Mathlib.Logic.Equiv.Fintype
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Compile

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Local
open Lookup Equiv Function Classical

variable {U I : Type}

abbrev Bits (U : Type) := U → Bool
abbrev Op (U : Type) := Perm (Bits U)

def peek (e : I ↪ U) (x : Bits U) : Bits I := x ∘ e

def patch (e : I ↪ U) (x : Bits U) (p : Bits I) : Bits U :=
  Function.extend e p x

theorem changed (e : I ↪ U) (x p i) : patch e x p (e i) = p i :=
  e.injective.extend_apply _ _ _

theorem unchanged {e : I ↪ U} (x p) {u} (h : u ∉ Set.range e) :
    patch e x p u = x u := dite_eq_right h

def write (e : I ↪ U) (g : Op I) (x : Bits U) := patch e x (g (peek e x))

theorem peek_write (e : I ↪ U) (g : Op I) (x) :
    peek e (write e g x) = g (peek e x) := funext fun _ => changed ..

theorem write_one (e : I ↪ U) (x) : write e 1 x = x := by
  funext u; unfold write
  by_cases h : u ∈ Set.range e
  · obtain ⟨_,rfl⟩ := h; exact changed ..
  · exact unchanged _ _ h

theorem write_mul (e : I ↪ U) (g h : Op I) (x) :
    write e (g*h) x = write e g (write e h x) := by
  funext u
  by_cases k : u ∈ Set.range e
  · obtain ⟨i,rfl⟩ := k
    change peek e (write e (g*h) x) i = peek e (write e g (write e h x)) i
    rw [peek_write,peek_write,peek_write]; rfl
  · unfold write; rw [unchanged _ _ k,unchanged _ _ k,unchanged _ _ k]

/-- Local gate on an embedded block. -/
def localize (e : I ↪ U) : Op I →* Op U where
  toFun g := ⟨write e g,write e g⁻¹,
    fun x => by rw [← write_mul,inv_mul_cancel,write_one],
    fun x => by rw [← write_mul,mul_inv_cancel,write_one]⟩
  map_one' := Equiv.ext (write_one e)
  map_mul' g h := Equiv.ext (write_mul e g h)

theorem at_bit (e : I ↪ U) (g : Op I) (x i) :
    localize e g x (e i) = g (peek e x) i := changed ..

theorem off {e : I ↪ U} (g : Op I) (x) {u} (h : u ∉ Set.range e) :
    localize e g x u = x u := unchanged _ _ h

def move (σ : Perm U) : Op U := Equiv.arrowCongr σ (Equiv.refl _)
@[simp] theorem here (σ : Perm U) (x u) : move σ x (σ u) = x u := by
  change x (σ.symm _) = _; simp

def Pres (s : Finset U) (g : Op U) :=
  ∀ x y, (∀ i ∈ s, g x i = g y i) ↔ (∀ i ∈ s, x i = y i)

theorem local_pres (s : Finset U) (e : I ↪ U) (g : Op I) (k : ∀ i, e i ∈ s) :
    Pres s (localize e g) ∧
      ∀ x u, u ∉ s → localize e g x u = x u := by
  have f (g : Op I) {x y : Bits U} (h : ∀ i ∈ s, x i = y i) (u) (m : u ∈ s) :
      localize e g x u = localize e g y u := by
    by_cases r : u ∈ Set.range e
    · obtain ⟨i,rfl⟩ := r
      rw [at_bit,at_bit,show peek e x = peek e y from funext fun j => h _ (k j)]
    · rw [off _ _ r,off _ _ r,h _ m]
  constructor
  · intro x y; refine ⟨fun h => ?_, f g⟩
    simpa using (f g⁻¹ h)
  · exact fun _ _ m => off _ _ (by rintro ⟨i,rfl⟩; exact m (k i))

def lockBits (s : Finset U) (g : Op U) (x : Bits U) (i) :=
  if i ∈ s then g x i else x i

theorem lock_inj {s : Finset U} {g : Op U} (p : Pres s g) : Injective (lockBits s g) := by
  intro x y h
  replace h (i) := congrFun h i; unfold lockBits at h
  have k := (p x y).mp fun i m => by simpa [m] using h i
  funext i; by_cases m : i ∈ s
  · exact k i m
  · simpa [m] using h i

/-- If partition preserved, apply action on read bits only. -/
def lock [Finite U] (s : Finset U) (g : Op U) : Op U :=
  if h : Pres s g then Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (lock_inj h))
  else 1

theorem lock_eq [Finite U] {s : Finset U} {g : Op U} (p : Pres s g) (x i) :
    lock s g x i = if i ∈ s then g x i else x i := by rw [lock,dite_eq_left p]; rfl

theorem embed [Finite U] [Finite I] (h : Nat.card I ≤ Nat.card U) : Nonempty (I ↪ U) := by
  let := Fintype.ofFinite U; let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact Embedding.nonempty_of_card_le h

variable {S : Type}

/-- By coordinate permutation, can use fixed site within the reading,
putting the desired bits of the payload there. -/
theorem place [Finite I] [Finite S] (site : S ⊕ I ↪ U) (e : I ↪ U)
    (s : Finset I) (r : Finset U) (h : ∀ i ∈ s, e i ∈ r)
    (n : Nat.card (S ⊕ I) ≤ r.card) :
    ∃ σ : Perm U,
      (∀ i ∈ s, σ (e i) = site (.inr i)) ∧
      (∀ j, site j ∈ r.map σ.toEmbedding) := by
  let := Fintype.ofFinite I; let := Fintype.ofFinite S
  obtain ⟨f⟩ := embed (show Nat.card (S ⊕ I) ≤ Nat.card r by simpa [Nat.card_eq_fintype_card] using n)
  obtain ⟨ρ,k⟩ := Perm.exists_extending_pair (fun i : s => f (.inr i))
    (fun i : s => (⟨e i,h i i.2⟩ : r))
    (fun _ _ z => Subtype.ext (Sum.inr.inj (f.injective z)))
    (fun _ _ z => Subtype.ext (e.injective (congrArg Subtype.val z)))
  obtain ⟨σ,a⟩ := Perm.exists_extending_pair (fun j => (ρ (f j)).val) site
    (Subtype.val_injective.comp (ρ.injective.comp f.injective)) site.injective
  refine ⟨σ, ?_, fun j => Finset.mem_map.mpr ⟨_,(ρ (f j)).property,a j⟩⟩
  intro i m
  specialize a (.inr i)
  have z := k ⟨i,m⟩
  rw [show ρ (f (.inr i)) = _ from z] at a; exact a

def house (site : S ⊕ I ↪ U) : Perm (Bits S × Bits I) →* Op U :=
  (localize site).comp (sumArrowEquivProdArrow ..).symm.permCongrHom.toMonoidHom

def slot (site : S ⊕ I ↪ U) : I ↪ U := ⟨fun i => site (.inr i),
  fun _ _ h => Sum.inr.inj (site.injective h)⟩

theorem house_payload (site : S ⊕ I ↪ U) (g : Op I) :
    house site (payload g) = localize (slot site) g := by
  unfold house
  rw [MonoidHom.comp_apply]
  refine Equiv.ext fun x => funext fun u => ?_
  by_cases h : u ∈ Set.range site
  · obtain ⟨j,rfl⟩ := h
    rw [at_bit]
    cases j with
    | inr i => exact (at_bit (slot site) g x i).symm
    | inl j =>
      have m : site (.inl j) ∉ Set.range (slot site) := by
        rintro ⟨_,e⟩; cases site.injective e
      rw [off _ _ m]; rfl
  · rw [off _ _ h]
    exact (off _ _ (by rintro ⟨_,rfl⟩; exact h ⟨_,rfl⟩)).symm

theorem read_match [Finite I] (r : Finset U) (s : Finset I)
    (e f : I ↪ U) (σ : Perm U) (hit : ∀ i ∈ s, σ (e i) = f i)
    (back : ∀ i, e i ∈ r → i ∈ s)
    (g : Op I) (p : Pres s g) (x) (u) (m : u ∈ r) :
    localize f (lock s g) (move σ x) (σ u) = localize e g x u := by
  by_cases h : u ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    have k := back i m
    rw [hit i k,at_bit,at_bit,lock_eq p,ite_eq_left k]
    exact (p _ _).mpr (fun j z => by
      change move σ x (f j) = _; rw [← hit j z,here]; rfl) i k
  rw [off _ _ h,← here σ x u]
  by_cases z : σ u ∈ Set.range f
  · obtain ⟨i,a⟩ := z
    have k : i ∉ s := fun w => h ⟨_,σ.injective ((hit i w).trans a)⟩
    rw [← a,at_bit,lock_eq p,ite_eq_right k]; rfl
  exact off _ _ z

theorem gate_click {A X : Type} {ok : Perm X → Prop} {f : A → Perm (S × X)}
    (g : Gate ok f) : Click f := by
  rcases g with ⟨_,k⟩ | ⟨_,_,k⟩
  · exact ⟨_,k⟩
  · exact ⟨_,fun a => Or.inr (k a)⟩

/-- Small block recoder preserving the subpacket read. After one
coordinate permutation, its read action is implemented by a word from
a short menu of gates pure on the permuted read set. -/
theorem small_menu [Finite I] [Finite U] (source : Finset (Op I)) (m : ℕ)
    (adm : source.card * 2^(Nat.card I) ≤ 2^m)
    (room : m*(m+1) + Nat.card I ≤ Nat.card U) :
    ∃ menu : Finset (Op U), menu.card ≤ length m (Nat.card I) + 1 ∧
      ∀ (g : Op I), g ∈ source →
        ∀ (e : I ↪ U) (r : Finset U) (s : Finset I), (∀ i, e i ∈ r ↔ i ∈ s) →
          m*(m+1) + Nat.card I ≤ r.card → Pres s g →
          ∃ (σ : Perm U) (w : Fin (length m (Nat.card I)) → Op U),
            (∀ j, w j ∈ menu ∧ Pres (r.map σ.toEmbedding) (w j) ∧
              ∀ x u, u ∉ r.map σ.toEmbedding → w j x u = x u) ∧
            ∀ x u, u ∈ r → word w (move σ x) (σ u) = localize e g x u := by
  let := Fintype.ofFinite I
  let D := Fin (m*(m+1))
  obtain ⟨site⟩ := embed (show Nat.card (D ⊕ I) ≤ Nat.card U by simpa [D,Nat.card_eq_fintype_card] using room)
  let target (a : source × Finset I) := lock a.2 a.1.val
  obtain ⟨w,h,val⟩ := lookup (S := Bits D) (m := m) (n := Nat.card I)
    (fun _ => ())
    (by simpa [Nat.card_eq_fintype_card] using adm)
    (by simp [Bits,D,Nat.card_eq_fintype_card])
    (by simp [Bits,Nat.card_eq_fintype_card]) false target
    (fun _ => ⟨fun _ _ => Iff.rfl, by simp⟩)
  choose turn step using fun j => gate_click (h j)
  refine ⟨insert 1 (Finset.univ.image fun j => house site (turn j)), ?_, ?_⟩
  · exact (Finset.card_insert_le ..).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) _)
  intro g hg e r s eq n p
  obtain ⟨σ,hit,fits⟩ := place site e s r (fun i => (eq i).mpr)
    (by simpa [D,Nat.card_eq_fintype_card] using n)
  let a := ((⟨g,hg⟩ : source),s)
  refine ⟨σ,fun j => house site (w j a), ?_, ?_⟩
  · intro j
    refine ⟨?_,local_pres _ site _ fits⟩
    rcases step j a with z|z
    · simp [z]
    · dsimp only; rw [z]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  · rw [← map_word,val,house_payload]
    exact read_match r s e (slot site) σ hit (fun i => (eq i).mp) g p

end OAI.NumberTheory.RankCircuits.XTR.Local
