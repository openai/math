module
public import OAI.NumberTheory.EllipticRank.Engine.Syntax
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine.Alphabet
open Cardinal Function Classical
set_option synthInstance.maxSize 4096

universe u v
variable {s : Alphabet}

instance : Infinite s.Fund :=
  Infinite.of_injective _ (Sum.inl_injective (α := ℕ))

instance : Infinite s.Store :=
  Infinite.of_injective (fun x : s.Fund => Store.mk ⟨0,0,0,x⟩ x) (by intro _ _ e; cases e; rfl)

def Fits (s : Alphabet) (α : Type*) : Prop := Nonempty (α ↪ s.Fund)

namespace Fits

variable {α : Type u} {β : Type v}

theorem fund : s.Fits s.Fund := ⟨.refl _⟩

theorem direct (f : α → s.Fund) (i : Injective f) : s.Fits α := ⟨⟨f,i⟩⟩

theorem inj (f : α → β) (h : s.Fits β) (i : Injective f) : s.Fits α :=
  direct _ ((Classical.choice h).injective.comp i)

theorem surj (f : α → β) (h : s.Fits α) (i : Surjective f) : s.Fits β :=
  inj _ h (injective_surjInv i)

theorem prod (h : s.Fits α) (k : s.Fits β) : s.Fits (α × β) := by
  apply inj _ ?_ ((Classical.choice h).prodMap (Classical.choice k)).injective
  show #(s.Fund × s.Fund) ≤ #s.Fund
  rw [mk_prod,lift_id,mul_eq_self (aleph0_le_mk _)]

theorem sigma {γ : α → Type*} (h : s.Fits α) (k : ∀ x, s.Fits (γ x)) :
    s.Fits (Σ x, γ x) :=
  inj (fun p => (p.1,Classical.choice (k p.1) p.2)) (h.prod fund)
    (by
      rintro ⟨x,y⟩ ⟨x',y'⟩ e
      obtain rfl : x = x' := congrArg Prod.fst e
      obtain rfl : y = y' := (Classical.choice (k x)).injective (congrArg Prod.snd e)
      rfl)

theorem list (h : s.Fits α) : s.Fits (List α) := by
  apply inj _ ?_ (List.map_injective_iff.mpr (Classical.choice h).injective)
  show #(List s.Fund) ≤ #s.Fund
  exact (mk_list_le_max _).trans (max_le (aleph0_le_mk _) le_rfl)

theorem option (h : s.Fits α) : s.Fits (Option α) :=
  surj List.head? h.list (by rintro (_|x); exact ⟨[],rfl⟩; exact ⟨[x],rfl⟩)

theorem finset (h : s.Fits α) : s.Fits (Finset α) :=
  surj List.toFinset h.list (fun x => ⟨x.toList,by simp⟩)

theorem nat : s.Fits ℕ :=
  direct (fun x => (Sum.inl x)) (by intro _ _ e; cases e; rfl)

theorem real : s.Fits ℝ :=
  direct (fun x => (Sum.inr (Sum.inl x))) (by intro _ _ e; cases e; rfl)

theorem tag : s.Fits s.Tag :=
  direct (fun x => (Sum.inr (Sum.inr (Sum.inl x)))) (by intro _ _ e; cases e; rfl)

theorem target : s.Fits s.Target :=
  direct (fun x => (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) (by intro _ _ e; cases e; rfl)

theorem coef {k} {a} : s.Fits (s.Coef k a) :=
  direct (fun x => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k,a,x⟩)))))) (by intro _ _ e; cases e; rfl)

theorem sensor {a} : s.Fits (s.Sensor a) :=
  direct (fun x => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨a,x⟩)))))) (by intro _ _ e; cases e; rfl)

theorem owner : s.Fits s.Owner :=
  inj (fun x => (x.time,x.level,x.nonce,x.handle))
    (real.prod (nat.prod (nat.prod fund))) (by rintro ⟨⟩ ⟨⟩; simp)

theorem store : s.Fits s.Store :=
  inj (fun x => (x.owner,x.localId)) (owner.prod fund) (by rintro ⟨⟩ ⟨⟩; simp)

theorem key : s.Fits s.Key :=
  inj (fun x => (x.tag,x.time,x.store)) (tag.prod (real.prod store)) (by rintro ⟨⟩ ⟨⟩; simp)

theorem expr {a} : s.Fits (s.Expr a) := by
  let spell (k : Σ i : s.Key, s.Coef i.tag a) : s.Expr a := DFinsupp.single k.1 k.2
  apply surj (fun l => (l.map spell).sum) ((key.sigma fun _ => coef).list)
  intro x
  induction x using DFinsupp.induction with
  | h0 => exact ⟨[],rfl⟩
  | ha i b _ _ _ ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨⟨i,b⟩::l,by simp [spell]⟩

theorem claim : s.Fits s.Claim :=
  surj (fun p : Σ a : s.Target, s.Sensor a × ℝ × s.Expr a =>
    ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩)
    (target.sigma fun _ => sensor.prod (real.prod expr))
    fun c => ⟨⟨c.target,c.sensor,c.offset,c.expr⟩,rfl⟩

theorem message : s.Fits s.Message :=
  inj (fun x => (x.parents,x.guard,x.tie))
    (owner.finset.prod (claim.finset.prod
      (target.sigma fun _ => sensor.prod (expr.prod expr)).option))
    (by rintro ⟨⟩ ⟨⟩; simp)

end Fits

instance : Inhabited s.Owner :=
  ⟨⟨0,0,0,Sum.inl 0⟩⟩

def Owner.socket (o : s.Owner) : s.Socket :=
  let f : s.Store ↪ s.Fund := Classical.choice Fits.store
  ⟨fun x => ⟨o, f x⟩,fun _ _ h => f.injective (congrArg Store.localId h)⟩

@[simp] theorem Owner.socket_owner (o : s.Owner) (x : s.Store) :
    (o.socket x).owner = o := rfl

def messageCode (s : Alphabet) : s.Message ↪ s.Fund :=
  Classical.choice Fits.message

/-! Memory partitioning -/

theorem partition_exists (I : Type) [Finite I] [Nonempty I] :
    Nonempty (I × s.Store ≃ s.Store) := by
  rw [← Cardinal.eq, mk_prod, lift_id'.{0,1}]
  apply Cardinal.mul_eq_right (aleph0_le_mk _)
  · refine le_trans ?_ (aleph0_le_mk _)
    simp
  · simp

def channel (s : Alphabet) (I : Type) (i : I) : s.Socket :=
  if h : Finite I then by
    letI := h; haveI : Nonempty I := ⟨i⟩
    let e : I × s.Store ≃ s.Store := Classical.choice (partition_exists I)
    exact ⟨fun x => e (i,x), fun _ _ he => congrArg Prod.snd (e.injective he)⟩
  else Embedding.refl _

variable {I : Type} [Finite I]

theorem channel_joint : Injective (Function.uncurry fun i : I => ⇑(s.channel I i)) := by
  rcases isEmpty_or_nonempty I with h | h
  · rintro ⟨i,_⟩; exact isEmptyElim i
  simp only [channel,dite_eq_left (inferInstance : Finite I)]
  exact (Classical.choice (partition_exists (s := s) I)).injective

theorem channel_surj [Nonempty I] (x : s.Store) : ∃ i y, s.channel I i y = x := by
  obtain ⟨⟨i,y⟩,e⟩ := (Classical.choice (partition_exists (s := s) I)).surjective x
  simp only [channel,dite_eq_left (inferInstance : Finite I)]
  exact ⟨i,y,e⟩
