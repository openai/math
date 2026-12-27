module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Metric
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-! # Acting on elements

The local jump calculation uses both endomorphism rings (multiplication is
composition) and elements (Freyd-Mitchell). Here are some convenient lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Jump
open SharedCat FM
attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Abelian C] {X Y : C}

def act (a : End X) : El X →ₗ[R C] El X :=
  ap a.coeHom

scoped notation:69 a:70 " ❯ " x:69 => act a x

lemma act_ext {a b : End X} (h : ∀ x, a ❯ x = b ❯ x) : a = b :=
  FM.ap_ext h

@[simp] lemma zero_act (x : El X) : (0 : End X) ❯ x = 0 := FM.ap_zero x

@[simp] lemma one_act (x : El X) : (1 : End X) ❯ x = x := FM.ap_id x

@[simp] lemma add_act (a b : End X) (x : El X) : (a + b) ❯ x = a ❯ x + b ❯ x :=
  FM.ap_add _ _ _

@[simp] lemma mul_act (a b : End X) (x : El X) : a * b ❯ x = a ❯ b ❯ x :=
  FM.ap_comp _ _ _


@[simp] lemma neg_act (a : End X) (x : El X) : (-a) ❯ x = -(a ❯ x) :=
  FM.ap_neg _ _

@[simp] lemma sub_act (a b : End X) (x : El X) : (a-b) ❯ x = a ❯ x - b ❯ x :=
  FM.ap_sub _ _ _

@[simp] lemma sum_act {ι : Type*} (s : Finset ι) (a : ι → End X) (x : El X) :
    (∑ i ∈ s, a i) ❯ x = ∑ i ∈ s, a i ❯ x := by simp [act]

@[simp] lemma natCast_act (n : ℕ) (x : El X) : (n : End X) ❯ x = n • x := by
  induction n <;> simp [*, add_smul]

@[simp] lemma intCast_act (z : ℤ) (x : El X) : (z : End X) ❯ x = z • x := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp [add_smul]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Commute.acts {a b : End X} (h : Commute a b) (x : El X) :
    a ❯ b ❯ x = b ❯ a ❯ x := by rw [← mul_act, h.eq, mul_act]

lemma commute_iff_act {a b : End X} : Commute a b ↔ ∀ x, a ❯ b ❯ x = b ❯ a ❯ x :=
  ⟨fun h => h.acts, fun h => act_ext fun x => by rw [mul_act,mul_act,h]⟩


lemma exists_end (r : El X → El X → Prop)
    (hex : ∀ x, ∃! y, r x y)
    (ha : ∀ {x y x' y'}, r x y → r x' y' → r (x+x') (y+y'))
    (hs : ∀ {x y}, r x y → ∀ z : FM.R C, r (z • x) (z • y)) :
    ∃ e : End X, ∀ x, r x (e ❯ x) := by
  choose f hf hu using hex
  let g : El X →ₗ[FM.R C] El X :=
    { toFun := f
      map_add' := fun _ _ => (hu _ _ (ha (hf _) (hf _))).symm
      map_smul' := fun z _ => (hu _ _ (hs (hf _) z)).symm }
  refine ⟨End.coeEnd (FM.ofEl g), fun x => ?_⟩
  simp only [act,End.coeHom_coeEnd, FM.ap_ofEl]
  exact hf x

def reach (e : End X) := imageSubobject e.coeHom

lemma mem_reach {e : End X} {x} : x ∈ reach e ↔ ∃ y, e ❯ y = x :=
  FM.mem_imageSubobject ..

lemma act_mem_reach (e : End X) (x) : e ❯ x ∈ reach e :=
  mem_reach.mpr ⟨x,rfl⟩

lemma mem_reach_idem {e : End X} (h : IsIdempotentElem e) {x} :
    x ∈ reach e ↔ e ❯ x = x := by
  rw [mem_reach]
  refine ⟨?_,fun h => ⟨x,h⟩⟩
  rintro ⟨y,rfl⟩; rw [← mul_act, h.eq]


def dead (e : End X) := kernelSubobject e.coeHom

lemma mem_dead {e : End X} {x} : x ∈ dead e ↔ e ❯ x = 0 :=
  FM.mem_kernelSubobject ..

def Sends (a : End X) (S T : Subobject X) :=
  ∀ ⦃x⦄, x ∈ S → a ❯ x ∈ T

abbrev Pres (a : End X) (S : Subobject X) := Sends a S S

variable {a b : End X} {S T S' T' : Subobject X}

lemma sends_push : Sends a S T ↔ S.push a.coeHom ≤ T := by
  constructor
  · intro h; refine FM.le_iff.mpr fun {x} hx => ?_
    obtain ⟨y,hy,rfl⟩ := (FM.mem_push ..).mp hx
    exact h hy
  · exact fun h _ hx => mem_of_le h ((FM.mem_push ..).mpr ⟨_,hx,rfl⟩)

lemma sends_pull : Sends a S T ↔ S ≤ T.pull a.coeHom := by
  rw [FM.le_iff]
  exact forall_congr' fun _ => imp_congr_right fun _ => (FM.mem_pull ..).symm

namespace Sends

lemma mono (h : Sends a S T) (hs : S' ≤ S) (ht : T ≤ T') : Sends a S' T' :=
  fun _ hx => mem_of_le ht (h (mem_of_le hs hx))

lemma le (hs : S ≤ T) : Sends (1 : End X) S T := by
  intro x hx; rw [one_act]; exact mem_of_le hs hx

lemma mul (ha : Sends a T T') (hb : Sends b S T) : Sends (a*b) S T' := by
  intro x hx; rw [mul_act]; exact ha (hb hx)


lemma add (ha : Sends a S T) (hb : Sends b S T) : Sends (a+b) S T := by
  intro x hx; rw [add_act]; exact T.add_mem (ha hx) (hb hx)

lemma neg (ha : Sends a S T) : Sends (-a) S T := by
  intro x hx; rw [neg_act]; exact T.neg_mem (ha hx)

lemma sub (ha : Sends a S T) (hb : Sends b S T) : Sends (a-b) S T :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

lemma inf (h : Sends a S T) (h' : Sends a S' T') : Sends a (S ⊓ S') (T ⊓ T') := by
  intro x hx; rw [FM.mem_inf] at *
  exact ⟨h hx.1, h' hx.2⟩

lemma sup (h : Sends a S T) (h' : Sends a S' T') : Sends a (S ⊔ S') (T ⊔ T') := by
  intro x hx
  rw [FM.mem_sup] at *
  obtain ⟨y,hy,z,hz,rfl⟩ := hx
  exact ⟨_,h hy,_,h' hz,(map_add ..).symm⟩

lemma reach_of_comm (h : Commute a b) : Pres a (reach b) := by
  intro x hx; obtain ⟨y,rfl⟩ := mem_reach.mp hx
  rw [h.acts]; exact act_mem_reach ..

lemma dead_of_comm (h : Commute a b) : Pres a (dead b) := by
  intro x hx; rw [mem_dead, h.symm.acts, mem_dead.mp hx, map_zero]

end Sends


def stabilizer (S : Subobject X) : Subring (End X) where
  carrier := {a | Pres a S}
  one_mem' := Sends.le le_rfl
  zero_mem' := fun x _ => by rw [zero_act]; exact S.zero_mem
  add_mem' := Sends.add
  neg_mem' := Sends.neg
  mul_mem' := Sends.mul

open scoped RankMetric

lemma closed_sends [Length C] {α : Type*} [TopologicalSpace α]
    {f : α → End X} {g h : α → Subobject X}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    IsClosed {x | Sends (f x) (g x) (h x)} := by
  simp only [sends_push]
  exact isClosed_le (RankMetric.continuous_push_pair.comp
    (Continuous.prodMk (show Continuous fun x => (f x).coeHom from hf) hg)) hh

lemma stabilizer_closed [Length C] (S : Subobject X) :
    IsClosed (stabilizer S : Set (End X)) :=
  closed_sends continuous_id continuous_const continuous_const

/-- Intertwining square, convenient on elements. -/
def Links (f : X ⟶ Y) (a : End X) (a' : End Y) :=
  ∀ x, ap f (a ❯ x) = a' ❯ ap f x

variable {f : X ⟶ Y} {a' b' : End Y}

lemma links_square :
    Links f a a' ↔ a.coeHom ≫ f = f ≫ a'.coeHom := by
  constructor
  · exact fun h => ap_ext fun x => by rw [ap_comp,ap_comp]; exact h x
  · exact fun h x => by rw [act, act, ← ap_comp, ← ap_comp, h]

lemma links_comm : Links a.coeHom b b ↔ Commute a b :=
  commute_iff_act.symm


namespace Links

lemma zero : Links f 0 0 := by intro; simp

lemma one : Links f 1 1 := by intro; simp

lemma add (ha : Links f a a') (hb : Links f b b') : Links f (a+b) (a'+b') := by
  intro; rw [add_act, map_add, ha, hb, add_act]

lemma sub (ha : Links f a a') (hb : Links f b b') : Links f (a-b) (a'-b') := by
  intro; rw [sub_act, map_sub, ha, hb, sub_act]

lemma mul (ha : Links f a a') (hb : Links f b b') : Links f (a*b) (a'*b') := by
  intro; rw [mul_act,ha,hb,mul_act]

lemma sum {ι : Type*} {s : Finset ι} {a : ι → End X} {a' : ι → End Y}
    (h : ∀ i ∈ s, Links f (a i) (a' i)) :
    Links f (∑ i ∈ s, a i) (∑ i ∈ s, a' i) := by
  intro x; rw [sum_act,map_sum,sum_act]
  exact Finset.sum_congr rfl fun i hi => h i hi x

lemma reach_mem (ha : Links f a a') {x} (hx : x ∈ reach a) : ap f x ∈ reach a' := by
  obtain ⟨y,rfl⟩ := mem_reach.mp hx
  rw [ha]; exact act_mem_reach ..

lemma dead_mem (ha : Links f a a') {x} (hx : x ∈ dead a) : ap f x ∈ dead a' := by
  rw [mem_dead, ← ha, mem_dead.mp hx, map_zero]

end Links
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
