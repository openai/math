module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Tie
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas.Hue

/-! # Cupping with relative cochains clears poles -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas

open CategoryTheory NumberTheory.Langlands.AG QIdeal Gm

lemma kernel_induction {A B : Bix} (f : A.Hom B) {n} (x : A.totalX n)
    (hx : f.total.f n x = 0) (P : A.totalX n → Prop) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (single : ∀ i j (e : i+j=n) y, (f.col i).f j y = 0 → P (A.single e y)) :
    P x := by
  have h : (∑ k, Pi.single (M:=A.entries) k (x k)) = x := by
    funext k; rw [Finset.sum_apply,Fintype.sum_pi_single]
  rw [← h]
  exact Finset.sum_induction _ _ add zero fun k _ =>
    single _ _ (Finset.mem_antidiagonal.mp k.property) _ (congrFun hx k)

variable {K : Type} [CommRing K] {X E T : Spc} (u : X ⟶ spec K)
    {P : Family X} (s : Stamp X) (e : Frames s.L P)
    {f : E ⟶ X} (df : s.ideal.Defines f)
    (a : ∀ n (w : P.Word (n+1)), IsAffine (P.meet w))
    {j : T ⟶ X} (hj : s.ideal.pull j = ⊤)

public noncomputable abbrev over (u : X ⟶ spec K) (P : Family X) := times u P (self full)

include df a

lemma lifts_item {n k} (x : (canvas full u P).bix.X n k)
    (hx : ((advance u P f).bix.col n).f k x = 0) :
    ∃ y, ((advance u P j).bix.col n).f (k+1) y =
      ((over (j ≫ u) (P.pull j)).bix.col (Nat.zero_add n)).cup (Nat.add_comm 1 k)
        (hue (j ≫ u) (rainbow s e j hj)) (((advance u P j).bix.col n).f k x) := by
  let v := j ≫ u
  let b := rainbow s e j hj
  let Q := P.pull j
  let α : Δ 1 (n+1) := .front (by omega)
  have step (w : Q.Word (n+1)) :=
    Needle.tie (P.base w ≫ u) s (x w) (a _ w) (e.slice (P.meetSlice w (α 0)))
      (df.pull (P.pull_isPullback f w).flip) (congrFun hx w)
      ((P.pullHom j).meet w) (b.val (Q.meetSlice w (α 0))) (rainbow_val ..)
  choose y hy using step
  refine ⟨y,?_⟩
  rw [CoCx.Pair.formula,Δ.back_self,CoCx.map_id]
  funext w
  exact (hy w).trans (congrArg
    (fun t => ((product K (self full)).app (Q.base w ≫ v)).cup (Nat.add_comm 1 k) t _)
    (map_hue v b α w).symm)

public lemma lifts_shade {n} (x : (canvas full u P).total.X n)
    (hx : (advance u P f).total.f n x = 0) :
    ∃ y, (advance u P j).total.f (n+1) y =
      (over (j ≫ u) (P.pull j)).total.cup (Nat.add_comm 1 n)
        (shade (j ≫ u) (rainbow s e j hj)) ((advance u P j).total.f n x) := by
  let v := j ≫ u
  let p := (over v (P.pull j)).bix
  let b := rainbow s e j hj
  let g := (advance u P j).bix
  suffices ∃ y, g.total.f (n+1) y =
      p.total.cup (Nat.add_comm 1 n) (shade v b) (g.total.f n x) from this
  refine kernel_induction (advance u P f).bix x hx
    (fun x => ∃ y, g.total.f (n+1) y =
      p.total.cup (Nat.add_comm 1 n) (shade v b) (g.total.f n x)) ?_ ?_ ?_
  · exact ⟨0, by rw [map_zero,map_zero,map_zero]⟩
  · rintro _ _ ⟨y,r⟩ ⟨z,t⟩
    exact ⟨y+z, by rw [map_add,r,t,map_add,map_add]⟩
  · intro i k l z h
    obtain ⟨w,h'⟩ := lifts_item u s e df a hj z h
    refine ⟨sgn (1*i) • (canvas full u P).bix.single (by omega) w,?_⟩
    rw [map_zsmul,g.total_single,g.total_single,shade,
      p.total_single _ _ _ (Nat.zero_add i) (Nat.add_comm 1 k)]
    exact congrArg _ (congrArg _ h')

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas
