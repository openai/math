module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Pool
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Copy

/-!
# Cloning and lifting

Pairs of copies support relative lifting. Overlap with any countable
observation uses only countably many ports; decoded tuple there suffices
for checking compatibility.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set

variable {W : Field} {S : Set (Endo W)}

/-- Two independent generic solutions, with controlled overlap. -/
public structure Pairing (S : Set (Endo W)) (p q : Endo W) : Prop where
  fst : p ∈ S
  snd : q ∈ S
  surj : ∀ m ∈ S, ∀ n ∈ S, ∃ k, k*p=m ∧ k*q=n
  lift : ∀ {α : Type} [Countable α] (y : α → X W), ∃ a b : ℕ → X W,
    ∀ m ∈ S, ∀ n ∈ S, ∀ r : Endo W, m • a = (r*p) • a → n • b = (r*q) • b →
      ∃ k, k*p=m ∧ k*q=n ∧ k • y = r • y

private def input (B : Pool W) (c : Copy S) : ℕ → X W :=
  var ∘ c.dec ∘ B.read

private theorem agrees (B : Pool W) (c : Copy S) (m r : Endo W)
    (h : m • input B c = (r*c.f) • input B c) :
    EqOn (m.values ∘ c.dec) r.values (vars c.s ∩ vars B.s) := by
  intro v hv
  refine Eq.trans ?_ ((c.link r _).mp rfl hv.1).symm
  rw [← B.read_idx v hv.2]
  exact congrFun h _

private theorem join (c d : Copy S) (dis : Disjoint c.s d.s)
    {m n : Endo W} (hm : m ∈ S) (hn : n ∈ S)
    {t : Set (Node W)} (b : Base t) (r : Endo W)
    (ec : EqOn (m.values ∘ c.dec) r.values (vars c.s ∩ vars t))
    (ed : EqOn (n.values ∘ d.dec) r.values (vars d.s ∩ vars t)) :
    ∃ k, k*c.f = m ∧ k*d.f = n ∧ EqOn k.values r.values (vars t) := by
  obtain ⟨z,a,h,g⟩ := (c.assigns m hm).glue (d.assigns n hn) c.base d.base
    (fun _ w => (disjoint_left.mp dis w.1 w.2).elim)
  obtain ⟨w,x,e,l⟩ := a.glue (r.assigns t) (c.base.union d.base) b (by
    rintro v ⟨h'|g',u⟩
    · exact (h h').trans (ec ⟨h',u⟩)
    · exact (g g').trans (ed ⟨g',u⟩))
  obtain ⟨k,q⟩ := x.realize ((c.base.union d.base).union b)
  refine ⟨k,(c.link ..).mpr (fun _ w => ?_),(d.link ..).mpr (fun _ w => ?_),
    fun _ w => (q (.inr w)).trans (l w)⟩
  · exact (q (.inl (.inl w))).trans ((e (.inl w)).trans (h w))
  · exact (q (.inl (.inr w))).trans ((e (.inr w)).trans (g w))

public theorem pairing {α : Type} [Countable α] (x : α → X W) (T : System W α)
    (trace : ∀ m : Endo W, m ∈ S ↔ T.sat (m • x))
    (ne : S.Nonempty) : ∃ p q, Pairing S p q := by
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat (Bool × ℕ)
  have two (i : Bool) := clone x T S trace ne (fun k => g (i,k))
    (fun _ _ e => congrArg Prod.snd (hg e))
  obtain ⟨c,h⟩ := two true
  obtain ⟨d,h'⟩ := two false
  have dis : Disjoint c.s d.s := disjoint_left.mpr (by
    intro n a b
    obtain ⟨_,e⟩ := h _ a
    obtain ⟨_,e'⟩ := h' _ b
    cases hg (e.trans e'.symm))
  refine ⟨_,_,c.mem,d.mem,?_,?_⟩
  · intro m hm n hn
    obtain ⟨k,a,b,_⟩ := join c d dis hm hn base_empty 1
      (fun _ h => h.2.elim) (fun _ h => h.2.elim)
    exact ⟨k,a,b⟩
  · intro β _ y
    obtain ⟨B,ok⟩ := pool y
    refine ⟨input B c,input B d,fun m hm n hn r a b => ?_⟩
    obtain ⟨k,a,b,e⟩ := join c d dis hm hn B.base r (agrees B c m r a) (agrees B d n r b)
    refine ⟨k,a,b,funext fun i => ?_⟩
    change k.act (y i) = r.act (y i)
    rw [← named (y i)]
    exact e (ok i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
