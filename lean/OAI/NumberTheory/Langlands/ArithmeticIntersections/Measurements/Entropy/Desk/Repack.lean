module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Elementary

/-!
# Joining bands and shrinking widths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter Multiset
open scoped Topology
open Thin

set_option autoImplicit false

open NumberField Ridge
open Real (log)

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]
  {A B : Stack V L} {T : Teller V} {c : ℝ} {x y z : Code L} {b : Post} [SaveAPI]

/-- After a disclosure, the remaining energy resides in any completing signal. -/
lemma Till.completes (p : Till T B b x c) (d : Tail A B b x y)
    (hz : z ≤ x) (k : x ≤ y ⊔ z) :
    energy B b z + energy A b y = energy A b x := by
  obtain ⟨D,h,q⟩ := p.reveal hz
  have e := q.exhaust two (fun i =>
    (((d.spent _).more ((View.mk two i).free h.focus)).sup (h.spent _)).quiet.mono k)
  conv_rhs => rw [← d.split,← h.split,e,zero_add]

section
variable {G : Type} [AddCommGroup G] (u v : L → G)

omit [VerticalSystem] [SaveAPI] [Finite L] [Nonempty L] in
lemma info_add_le : info (u+v) ≤ info u ⊔ info v :=
  (info_le_sup ..).mpr fun _ _ h k => congrArg₂ (· + · : G → G → G) h k

omit [VerticalSystem] [SaveAPI] [Finite L] [Nonempty L] in
lemma info_sub_le : info (u-v) ≤ info u ⊔ info v :=
  (info_le_sup ..).mpr fun _ _ h k => congrArg₂ (· - · : G → G → G) h k
end


namespace Leaf
variable {r : Leaf} {Y Z : Report}

lemma Has.join (hy : r.Has T Y) {b' : ℝ} (hn : 0 < r.N)
    (hz : Has { r with a := r.b, b := b' } T Z) {ε : ℝ} (he : 0 < ε) :
    ∃ X : Report, Has { r with b := b' } T X ∧
      Y.entropy + Z.entropy - r.P.d * log (2 * r.N) ≤ X.entropy ∧
      X.height ≤ Y.height + Z.height + ε := by
  obtain ⟨n,pos,L,_,_,A,d,y,z,u,v,p,e⟩ := hy.pair hz rfl (mul_pos he r.C.arch_pos)
  have ap : 0 < (n:ℝ)*r.C.arch := mul_pos (by positivity) r.C.arch_pos
  dsimp only at z p e
  obtain ⟨B,t,q⟩ := p.reveal (info_add_le y z)
  have w : Written { r with b := b' } (focus B d) y := by
    have u' := u.more t.focus
    refine ⟨u.box,u'.typed, fun g i => (u'.tag g i).glue ?_⟩
    have tag := View.Face.tag (P := r.P) (a := r.b) (b := b') (m := r.m)
      ((t.spent g).mono (col_le _ i))
    rw [show col (y+z) i = col y i+col z i from rfl] at tag
    simpa using tag.sub ((v.more t.focus).tag g i)
  have k : info y ⊔ info z ≤ info (y+z) ⊔ info y := by
    exact sup_le le_sup_right (by simpa using info_sub_le (y+z) y)
  have all := q.completes t le_sup_left k
  have bound := p.box (info_add_le y z) (fun i => (u.box i).add (v.box i)) (Nat.add_pos_left hn _)
    (fun g => ((u.typed g).sup (v.typed g)).mono (info_add_le ..))

  obtain ⟨_,hx,ex,h⟩ := q.one pos (r := { r with b := b' }) w le_sup_left
  dsimp only at ex h bound
  rw [Nat.cast_add, ← two_mul] at bound
  exact ⟨_,hx, le_of_mul_le_mul_right (by linarith) ap,
    le_of_mul_le_mul_right (by linarith) ap⟩

lemma Has.shrink (hy : r.Has T Y) {N' K B : ℕ} (hb : 0 < B) (hs : r.N ≤ K*B)
    (hz : Has { r with N := N' } T Z) {ε : ℝ} (he : 0 < ε) :
    ∃ Y' Z' : Report,
      Has { r with N := K } T Y' ∧ Has { r with N := r.N+B*N' } T Z' ∧
      Y.entropy + Z.entropy ≤ Y'.entropy + Z'.entropy ∧
      Y'.height + Z'.height ≤ Y.height + Z.height + ε := by
  obtain ⟨n,pos,L,_,_,A,d,y₀,z₀,u,v,p,e⟩ := hy.pair hz rfl (mul_pos he r.C.arch_pos)
  obtain ⟨y,ey,by',u⟩ := u.normalize
  obtain ⟨z,ez,bz,v⟩ := v.normalize
  rw [← ey,← ez] at p e
  have ap : 0 < (n:ℝ)*r.C.arch := mul_pos (by positivity) r.C.arch_pos
  dsimp only at z bz p e
  let s := y + B • z
  let scale (v : Fin n → _) := fun i => r.P.quo B (v i)
  let t := scale ∘ y
  have bz' : info (B • z) ≤ info z := info_map_le z (B • ·)
  have ls : info s ≤ info y ⊔ info z :=
    (info_add_le ..).trans (sup_le_sup le_rfl bz')
  have lt : info t ≤ info y ⊔ info z := (info_map_le ..).trans le_sup_left

  have qs : scale ∘ s = t + z :=
    funext fun i => funext fun j => Grid.quo_add hb (y i j) (z i j)
  have tv g := (u.typed g).sup (v.typed g)
  have ws : Written { r with N := r.N+B*N' } (focus A d) s :=
    ⟨fun i => ((by' i).add ((bz i).smul hb)).box,fun g => (tv g).mono ls,fun g i => (u.tag g i).add ((v.tag g i).nsmul _)⟩
  obtain ⟨_,D,h1,e1,k,q⟩ := p.send pos (r := { r with N := r.N+B*N' }) ws ls
  have wt : Written { r with N := K } (focus D d) t := by
    refine ⟨fun i => ((by' i).quo hb hs).box,fun g => ((tv g).mono lt).more (g.free k.focus), ?_⟩
    intro g i
    rw [← show scale ∘ s - z = t by rw [qs,add_sub_cancel_right]]
    exact ((k.spent g).mono ((col_le (scale ∘ s) i).trans (info_map_le ..))).tag.sub ((v.more k.focus).tag g i)
  obtain ⟨_,h2,e2,h⟩ := q.one pos (r := { r with N := K }) wt lt
  have kz : info z ≤ info s ⊔ info t := by
    refine le_trans ?_ (sup_le_sup (info_map_le s (scale)) le_rfl)
    rw [qs]; simpa using info_sub_le (t+z) t
  have ky : info y ≤ info s ⊔ info t := by
    rw [← show s - B • z = y by exact add_sub_cancel_right ..]
    exact (info_sub_le ..).trans (sup_le le_sup_left (bz'.trans kz))
  have all := q.completes k lt (sup_le ky kz)
  dsimp only at e1 e2 h
  exact ⟨_,_,h2,h1, le_of_mul_le_mul_right (by linarith) ap,
    le_of_mul_le_mul_right (by linarith) ap⟩

end Leaf

namespace Teller
variable {P : Palette} {o : Pole} {l h : ℝ} {m N : ℕ} {a t : ℝ} {Y Z : Report}

lemma join (v : Valid l h m a t N) (hy : T.pack P o l h m a t N Y)
    (hz : T.pack P o l h m t c N Z) {ε : ℝ} (he : 0 < ε) :
    ∃ X, T.pack P o l h m a c N X ∧
      Y.entropy + Z.entropy - P.d * log (2*N) ≤ X.entropy ∧
      X.height ≤ Y.height + Z.height + ε := by
  obtain ⟨_,hx,h⟩ := (hy v.sector).join v.side (b' := c) (hz v.sector) he
  exact ⟨_,fun _ => hx,h⟩

lemma shrink (v : Valid l h m a t N) {N' K B : ℕ} (hs : N ≤ K * B)
    (hy : T.pack P o l h m a t N Y) (hz : T.pack P o l h m a t N' Z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Y' Z', T.pack P o l h m a t K Y' ∧ T.pack P o l h m a t (N+B*N') Z' ∧
      Y.entropy + Z.entropy ≤ Y'.entropy + Z'.entropy ∧
      Y'.height + Z'.height ≤ Y.height + Z.height + ε := by
  obtain ⟨_,_,h1,h2,h⟩ := (hy v.sector).shrink
    (Nat.pos_of_mul_pos_left (v.side.trans_le hs)) hs (N' := N') (hz v.sector) he
  exact ⟨_,_,fun _ => h1,fun _ => h2,h⟩

end Teller

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
