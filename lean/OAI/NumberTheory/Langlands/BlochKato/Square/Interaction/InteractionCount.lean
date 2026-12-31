module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Interaction
public import OAI.NumberTheory.Langlands.BlochKato.Square.PairSweep
import OAI.ArithmeticGeometry.Langlands.BareProduct

/-!
# From interaction count to sweeps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

namespace Interaction

open ArithmeticGeometry.Langlands

variable {C : Canopy} [MulAction Sym C.Crown] (I : Interaction C)

/-- Exact sweep inequality on passing families with mutually apart inputs. -/
def Count : Prop :=
  ∀ {p q : ℝ}, 0 < p → 0 < q → ∀ (n : ℕ)
    (z : C.Crown) (x s t : ℕ → C.Crown), Monotone x →
    (∀ k, s k ≤ x (k+1)) →
    (∀ k l, Apart (s k) (t l)) →
    (∀ k, I.pass (fun _ => p) (fun _ => q) (s k) (t k) z) →
    ∑ k ∈ Finset.range n,
      (diagonalLen p (s k) - diagonalLen p (x k)) * diagonalLen q (t k) ≤
      diagonalLen (p+q) z * q ^ 2

private def Held (s : Set Wire) (x : C.Crown) : Prop :=
  ∃ a ⊆ s, Local a ∧ Supports a x

variable {x y : C.Crown} {s t : Set Wire}

private theorem apart (d : Disjoint s t) (hx : Held s x) (hy : Held t y) : Apart x y :=
  let ⟨_,i,l,a⟩ := hx; let ⟨_,j,m,b⟩ := hy; ⟨_,_,l,m,a,b,d.mono i j⟩

private theorem held (hx : Held s x) (h : ∀ g : Sym, g • x = x → g • y = y) :
    Held s y :=
  let ⟨_,i,l,a⟩ := hx; ⟨_,i,l,a.imp h⟩

include I in
private theorem merge (hx : Held s x) (hy : Held s y) :
    Held s (x ⊔ y) ∧ Held s (x ⊓ y) := by
  obtain ⟨_,i,l,a⟩ := hx; obtain ⟨_,j,m,b⟩ := hy
  constructor
  · refine ⟨_, Set.union_subset i j,l.union m, fun g hg => ?_⟩
    exact (map_sup (I.perm g) x y).trans (congrArg₂ _ (a g (fun w h => hg w (.inl h)))
      (b g (fun w h => hg w (.inr h))))
  · refine ⟨_, Set.union_subset i j,l.union m, fun g hg => ?_⟩
    exact (map_inf (I.perm g) x y).trans (congrArg₂ _ (a g (fun w h => hg w (.inl h)))
      (b g (fun w h => hg w (.inr h))))

private def sweep (count : I.Count) (d : Disjoint s t) : PairSweep C where
  pass u v z x y := I.pass u v x y z ∧ Held s x ∧ Held t y
  merge := by
    rintro _ _ _ _ _ _ _ ⟨a,b,c⟩ ⟨a',b',c'⟩
    obtain ⟨g,h⟩ := merge I b b'; obtain ⟨k,l⟩ := merge I c c'
    exact ⟨⟨I.sup (I.mono le_rfl inf_le_left le_rfl a) (I.mono le_rfl inf_le_right le_rfl a')
        (apart d b l) (apart d b' l), g,l⟩,
      I.comm.mpr (I.sup (I.mono le_rfl inf_le_left le_rfl (I.comm.mp a))
        (I.mono le_rfl inf_le_right le_rfl (I.comm.mp a'))
        (apart d.symm c h) (apart d.symm c' h)), h,k⟩
  mask_pass := by
    rintro u v z x y ⟨a,b,c⟩ U V _ le
    refine ⟨?_, held b (fun g h => by rw [I.smul_mask,h]),
      held c (fun g h => by rw [I.smul_mask,h])⟩
    by_cases hx : u ∈ U; swap; · exact I.bot (mask_out hx _)
    by_cases hy : v ∈ V; swap; · exact I.comm.mpr (I.bot (mask_out hy _))
    exact I.mono (mask_le _ _ _) (mask_le _ _ _) (le hx hy) a
  move := by
    rintro _ _ _ _ _ ⟨a,b,c⟩ p q _ le
    rw [C.add] at le
    exact ⟨I.mono le_rfl le_rfl (le _) ((I.move p).mpr ((I.move_right q).mpr a)),
      held b (fun g h => by rw [I.smul_shift,h]),
      held c (fun g h => by rw [I.smul_shift,h])⟩
  count hp hq n z x a b hx hs h := count hp hq n z x a b hx hs
    (fun k l => apart d (h k).2.1 (h l).2.2) (fun k => (h k).1)

private theorem discard (h : I.reader.Natural x) (v) :
    Discard x (fun y => ∀ u, I.pass u v y ⊤ x) := by
  by_cases hv : 0 ≤ v
  · exact (I.first.test v x).mono fun y _ k => I.out_le.mp (k.trans (h hv))
  · rw [Pi.le_def] at hv
    obtain ⟨i,hi⟩ := not_forall.mp hv
    exact .exact_of (fun _ => I.comm.mpr (I.bot (leaf_eq_bot _ _ i (le_of_not_ge hi))))

private theorem discard_held (h : I.reader.Natural x) (l : Local s) (hx : Supports s x)
    (e : WireEmbedding) (fix : ∀ w ∈ s, e w = w) (u v) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ≤ x, Held (Set.range e) y ∧ I.pass u v y ⊤ x ∧ gap (x u) (y u) < ε := by
  obtain ⟨y,k,p,b⟩ := discard I h v u ε hε
  obtain ⟨a,m,hy⟩ := I.supported y
  obtain ⟨g,hg⟩ := e.exists_sym (l.union m)
  have fx := hx g (fun w hw => (hg w (.inl hw)).trans (fix w hw))
  refine ⟨g • y, ?_, ⟨_,Set.image_subset_range _ _,m.image e,?_⟩, ?_,?_⟩
  · rw [← fx]; exact (I.perm g).monotone k
  · rw [← e.act_eq m hy (fun w hw => hg w (.inr hw))]
    exact e.supports_act m hy
  · rw [← I.smul_top g, ← fx, I.smul]; exact p u
  · rw [← fx, I.smul_gap]; exact b

theorem sweeps (count : I.Count) (hx : I.reader.Natural x) (hy : I.reader.Natural y)
    (d : Apart x y) :
    ∃ T, Sweeps T x y := by
  obtain ⟨_,_,l,m,a,b,h⟩ := d
  obtain ⟨e,f,k,i,j⟩ := exists_wire_split l m h
  refine ⟨sweep I count k, ?_⟩
  intro u v ε hε
  obtain ⟨s,ls,n,p,r⟩ := discard_held I hx l a e i u v ε hε
  obtain ⟨t,lt,o,q,r'⟩ := discard_held I hy m b f j v u ε hε
  exact ⟨s,t,ls,lt,⟨I.inf₂ (I.mono le_rfl le_top le_rfl p)
    (I.mono le_top le_rfl le_rfl (I.comm.mp q)), n,o⟩,r,r'⟩

end Interaction

end OAI.NumberTheory.Langlands.BlochKato.Square
