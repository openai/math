module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Orbit
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Cube

/-! # Transfer along a finite family of places -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

open Deck Place Finset

variable {K L M : Type} [Field K] [Field L] [Field M]
  [Algebra L M] [CharZero L] [IsAlgClosed M]
  {R : Subring K} {S : Subring L}
  {A : Deck K} {B : Deck M}
  {I T : Type} [Fintype I] {n : ℕ}
local notation "inc" => algebraMap L M

def eval (A : Deck K) (R) (w : W A.I n) :
    (A.cech R).cycles n →+ K :=
  .mk' (fun x => x.val.val w) (fun _ _ => rfl)

lemma transfer_stage (h : A.Covers R) (k : B.Covers (S.map inc))
    (t : Trappable inc S B)
    (p : I → Place K M) {f}
    (r : ∀ i, A.Reads B (p i) R (S.map inc) f)
    (perm : ∀ g : Gal(M/L), ∃ e : Equiv.Perm I,
      ∀ i (w : W B.I n) y, y ∈ A.join R (w.map f) → g (p i y) = p (e i) y)
    (x : (A.cech R).H n) :
    ∑ i, act (r i).ground (h.germ x) ∈ (act (full_mem inc S)).range := by
  induction x using Cx.induction with
  | cls z hz =>
    let c i := (r i).pull.cycles n ⟨z,hz⟩
    have a (i) : act (r i).ground (h.germ ((A.cech R).cls z hz)) =
        k.germ ((B.cech _).π n (c i)) := act_reads _ (r i) h k _
    simp only [a,← map_sum]
    apply descend t k
    intro w
    apply fixed
    intro g
    obtain ⟨e,m⟩ := perm g
    change g (eval B _ w (∑ i, c i)) = eval B _ w (∑ i, c i)
    rw [map_sum,map_sum]
    exact Fintype.sum_equiv e _ _ (fun i => m i w _ (z.property _))

open Filter

lemma transfer (f : K →+* L) (P : Pool R)
    (h : A.Covers R) [Fintype T] {x : T → K} (a : Based A R x)
    (p : I → Place K M)
    (r : ∀ i y, y ∈ R → y ∈ (p i).dom ∧ p i y = inc (f y))
    (d : ∀ i t, x t ∈ (p i).dom)
    (perm : ∀ g : Gal(M/L), ∃ e : Equiv.Perm I,
      ∀ i t, g (p i (x t)) = p (e i) (x t))
    (hp : ∀ i, R ≤ (p i).pre ((R.map f).map inc))
    (z : (A.cech R).H n) :
    ∑ i, act (hp i) (h.germ z) ∈ (act (full_mem inc (R.map f))).range := by
  let Q := (P.map f).map inc
  let y (u : I × T) := p u.1 (x u.2)
  obtain ⟨N,hn⟩ := eventually_atTop.mp
    (eventually_all.mpr (fun u => Q.ne (y u)))
  obtain ⟨m,hm,k⟩ := ((cubes P x N).and (cubes Q y N)).exists
  have pol (i : I) (j : Fin m) (t) :
      pole P x (N+j) t ∈ (p i).dom ∧
      p i (pole P x (N+j) t) = pole Q y (N+j) (i,t) := by
    obtain ⟨u,v⟩ := r i _ (P.mem (N+j))
    have e : p i (x t - P (N+j)) = y (i,t) - Q (N+j) := by rw [(p i).sub (d _ _) u,v]; rfl
    obtain ⟨g,b⟩ := (p i).invert (sub_mem (d i t) u) (by
      rw [e]; exact sub_ne_zero.mpr (hn _ (Nat.le_add_right ..) _))
    exact ⟨g,b.trans (congrArg Inv.inv e)⟩
  have reads (i) : (cube P x N m).Reads (cube Q y N m) (p i)
      R ((R.map f).map inc) id := by
    refine ⟨hp i, fun j => adj_le ((hp i).trans ((p i).ahead adj_base)) ?_⟩
    rintro _ ⟨t,rfl⟩
    exact ⟨(pol i j t).1,adj_gens ⟨_,(pol i j t).2.symm⟩⟩
  choose e he using perm
  have gp (g : Gal(M/L)) (j : ℕ) (i t) :
      g (pole Q y j (i,t)) = pole Q y j (e g i,t) := by
    change g (p i (x t) - inc (f (P j)))⁻¹ = _
    rw [map_inv₀,map_sub,he,g.commutes]; rfl
  have trap := trappable k (fun j => pole Q y (N+j)) (fun _ => rfl) fun j g =>
    ⟨Equiv.prodCongr (e g) (Equiv.refl _), fun u => gp g (N+j) u.1 u.2⟩
  obtain ⟨z',zz⟩ := (cube_dom P x N m h a).descend h hm z
  rw [← zz]
  apply transfer_stage hm k trap p reads
  intro g
  refine ⟨e g,fun i w b hb => ?_⟩
  let D := ((p i).thenDo (.full g)).equalizer (p (e g i))
  have s : R ≤ D := fun b m =>
    ⟨⟨(r _ _ m).1,trivial⟩,(r _ _ m).1,by
      change g (p _ _) = _
      rw [(r _ _ m).2,(r (e g i) _ m).2,g.commutes]⟩
  have l : (cube P x N m).join R (w.map id) ≤ D := by
    refine join_le s (fun j => adj_le s ?_)
    rintro _ ⟨t,rfl⟩
    refine ⟨⟨(pol _ _ _).1,trivial⟩,(pol _ _ _).1,?_⟩
    change g (p _ _) = _
    rw [(pol _ _ _).2,(pol (e g i) _ _).2,gp]
  exact (l hb).2.2

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

