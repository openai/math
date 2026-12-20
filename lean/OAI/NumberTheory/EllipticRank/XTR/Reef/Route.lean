module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Surf

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

namespace Wire
open scoped Classical

variable {A B K : Type}
variable (s : K × A ↪ B)

def packet (k : K) (x : B → Bool) : A → Bool := fun i => x (s (k,i))
def load (x : K → A → Bool) (y : B → Bool) : B → Bool :=
  Function.extend s (fun p => x p.1 p.2) y

@[simp] theorem load_site (x y k i) : load s x y (s (k,i)) = x k i :=
  s.injective.extend_apply _ _ _

theorem load_off {j} (h : j ∉ Set.range s) (x y) : load s x y j = y j :=
  Function.extend_apply' _ _ _ h

def run (c : Finset K) (g : Equiv.Perm (A → Bool)) (x : B → Bool) :=
  load s (fun k => if k ∈ c then g (packet s k x) else packet s k x) x

@[simp] theorem packet_run (c g x k) :
    packet s k (run s c g x) = if k ∈ c then g (packet s k x) else packet s k x :=
  by funext; simp [packet,run]

theorem run_back (c g x) : run s c g.symm (run s c g x) = x := by
  funext j; by_cases h : j ∈ Set.range s
  · obtain ⟨⟨k,i⟩,rfl⟩ := h
    change packet s k (run s c g.symm (run s c g x)) i = packet s k x i
    rw [packet_run,packet_run]
    split <;> simp
  · simp [run,load_off _ h]

def push (c : Finset K) (g : Equiv.Perm (A → Bool)) : Equiv.Perm (B → Bool) :=
  ⟨run s c g,run s c g.symm,run_back s c g,run_back s c g.symm⟩

def move (p : Equiv.Perm A) : Equiv.Perm B :=
  Equiv.Perm.extendDomain (Equiv.prodCongr (Equiv.refl K) p) (Equiv.ofInjective _ s.injective)


@[simp] theorem move_site (p k i) : move s p (s (k,i)) = s (k,p i) :=
  Equiv.Perm.extendDomain_apply_image (Equiv.prodCongr (Equiv.refl K) p)
    (Equiv.ofInjective _ s.injective) (k,i)

theorem move_off (p) {j} (h : j ∉ Set.range s) : move s p j = j :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ h

variable {R I : Type} (e : R × K ≃ I)

def read (x : R → B → Bool) : I → A → Bool :=
  fun i => packet s (e.symm i).2 (x (e.symm i).1)

def write (x : I → A → Bool) (y : R → B → Bool) :=
  fun r => load s (fun k => x (e (r,k))) (y r)

@[simp] theorem read_write (x y) : read s e (write s e x y) = x := by
  funext i j; simp [read,write,packet]

theorem balanced : Std.Balanced (read s e) := by
  let D := {j // j ∉ Set.range s}
  refine ⟨R → D → Bool, ⟨fun x => (read s e x,fun r j => x r j),
    fun z => write s e z.1 (fun r j => if h : j ∉ Set.range s then z.2 r ⟨j,h⟩ else false),?_,?_⟩,
    fun _ => rfl⟩
  · intro x; funext r j; by_cases h : j ∈ Set.range s
    · obtain ⟨⟨k,i⟩,rfl⟩ := h; simp [write, read, packet]
    · simp only [write,load_off _ h,dite_eq_left h]
  · intro z; refine Prod.ext (by simp) ?_
    funext r j; simp only [write, load_off _ j.prop,dite_eq_left j.prop]
    rfl
