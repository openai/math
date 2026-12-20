module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMap
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Defs

/-!
# A small palette protecting separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open Sheet C06.PP

namespace Palette

abbrev Ix (d : ℕ → ℕ) := {r : Request // d r.p ≤ r.D}

inductive Lane (d : ℕ → ℕ)
  | base (r : Ix d)
  | sub (r : Ix d) (i : r.val.ix)

variable {d : ℕ → ℕ}

inductive Edge : Lane d → Lane d → Type
  | pr (r i) (j : Fin r.val.D) : Edge (.sub r i) (.base r)

abbrev shape (d : ℕ → ℕ) : Shape := ⟨Lane d, Edge⟩

variable {C R : Sheet}

def read (p : Rep (shape d) C) (r : Ix d) (i : r.val.ix) : C.Cut :=
  ((row (p.ob (Lane.base r)) r.val.D).lift (p.ob (Lane.sub r i))
    (fun j => p.arr (Edge.pr r i j))).im

abbrev leg (F : C.Map R) [F.Total] (A : C.Ob) : F.Link where
  src := A
  tgt := F.ob A
  iso := (F.ob A).id
  dom := F.dom_all A
  iso_on := by simp
  isIso := by simp

lemma leg_arr (F : C.Map R) [F.Total] {A B} {f : C.Arr} (h : f :ₒ A ⟶ B) :
    (leg F A).arr (leg F B) f = F.arr f := by
  apply Map.Link.arr_eq _ _ h.src
  · simp [h.src]
  · simp
    rwₒ [Arr.comp_id, Arr.id_comp]

lemma cut_read {p : Rep (shape d) C} (v : p.Valid)
    (F : C.Map R) [F.Total] [F.PP] (r : Ix d) (i : r.val.ix) :
    (rowLink (leg F (p.ob (Lane.base r))) r.val.D).cut (read p r i) =
      read (p.map F) r i := by
  let l := leg F (p.ob (Lane.base r))
  let m := leg F (p.ob (Lane.sub r i))
  unfold read
  rw [Map.Link.cut_im m, (rowLinked l r.val.D).arr_lift m rfl
    (fun j => v (Edge.pr r i j))]
  · dsimp [l, m]
    simp_rw [leg_arr F (v (Edge.pr r i _))]
    rfl
  · exact Stack.lift_on ..

lemma exists_good [C.Reg] [C.Length] (sep : CatSep d C) :
    ∃ p : Rep (shape d) C, p.Valid ∧
      ∀ r : Ix d, CatMeets r.val (p.ob (Lane.base r)) (read p r) := by
  choose A x hx using fun r : Ix d => sep r.val r.property
  let s (r : Ix d) := row (A r) r.val.D
  let p : Rep (shape d) C := {
    ob
      | Lane.base r => A r
      | Lane.sub r i => (s r).total.sub (x r i)
    arr
      | Edge.pr r i j => (s r).pr j ⊚ (s r).total.incl (x r i)
  }
  refine ⟨p, ?_, fun r => ?_⟩
  · rintro _ _ ⟨r, i, j⟩
    exact ((s r).pr_on j).comp ((s r).total.incl_on _)
  · have : read p r = x r := by
      funext i
      change ((s r).lift ((s r).total.sub (x r i))
        (fun j => (s r).pr j ⊚ (s r).total.incl (x r i))).im = _
      rw [(s r).lift_pr_comp (Ob.incl_on ..)]
      exact Ob.im_incl ((hx r).onRow i)
    rw [this]
    exact hx r

end Palette

open Palette

/-- Separation transfers along a span as soon as the palette lifts.
No tensor compatibility on either leg is needed. -/
theorem palette {N : Sheet} [N.Reg] [N.Length] (d : ℕ → ℕ)
    (q : Nonempty (N.Linear ℚ)) (sep : CatSep d N) :
    ∃ (Q : Shape) (p : Rep Q N), p.Valid ∧
      ∀ {B R : Sheet} [B.Length] [R.Length] (F : B.Map R) (G : N.Map R)
        [F.Total] [G.Total] [F.PP] [G.PP] [F.LengthPreserving] [G.LengthPreserving]
        (_ : Nonempty (B.Linear ℚ)) (_ : Nonempty (R.Linear ℚ))
        (b : Rep Q B),
        b.Valid → b.map F = p.map G → CatSep d B := by
  obtain ⟨p, v, hp⟩ := exists_good sep
  refine ⟨_, p, v, ?_⟩
  intro B R _ _ F G _ _ _ _ _ _ qb qr b vb eq r₀ hr
  let r : Ix d := ⟨r₀, hr⟩
  have h : CatMeets r.val ((b.map F).ob (Lane.base r)) (read (b.map F) r) := by
    rw [eq]
    have e := (hp r).link q qr (leg G (p.ob (Lane.base r)))
    simp only [cut_read v G r] at e
    exact e
  exact h.lift qb qr (leg F (b.ob (Lane.base r))) (fun i => ⟨_, cut_read vb F r i⟩)

end OAI.NumberTheory.BSD.RADCOM.Sep
