module
public import OAI.NumberTheory.BSD.RADCOM.C02.Productive
public import OAI.NumberTheory.BSD.RADCOM.C02.Anchor
public import OAI.NumberTheory.HeckeWeil.G.Embed
import OAI.NumberTheory.HeckeWeil.AR.Arithmetic

/-!
# Padding the set of places

At all new places the local web is the original generic web, with identity
solar map. This leaves `h` unchanged: new reference points act as
generic negative pairing terms, themselves geodesically convex
and submodular.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02.Padding

open OAI.NumberTheory.HeckeWeil AR Ent G

open scoped Classical

variable {P : Type} {active : P → Prop} {ν : P → ℝ}
  (pos : ∀ p, 0 < ν p) (S : Stage (fun p : Subtype active => ν p))

/-- Bundle the structure at one place. -/
structure Fiber where
  Y : Web S.F
  [lat : Lat Y]
  [blocks : Blocks Y]
  R {A : S.F} : S.X A → Y A
  solar {A : S.F} : AxialSolar (R (A := A))
  mono {A : S.F} : Monotone (R (A := A))
  act {A B : S.F} (g : A ⟶ᵍ B) (x : S.X A) :
    R (g ▷ᵍ x) = g ▷ᵍ R x
  ten {A B : S.F} (x : S.X A) (y : S.X B) :
    R (x ⊗ᵍ y) = R x ⊗ᵍ R y
  stk {A : S.F} (I : Slots) (x : I → S.X A) :
    R (stack I x) = stack I (fun i => R (x i))
  mx {A : S.F} (I : Slots) (g : I.GLQ) (x : S.X (S.F.copy I ▣ A)) :
    R (mix I g x) = mix I g (R x)

attribute [instance] Fiber.lat Fiber.blocks

abbrev original (p : Subtype active) : Fiber S where
  Y := S.Y p
  R := S.R p
  solar := S.solar p
  mono h := S.arith.mono p h
  act := S.R_act p
  ten := S.R_ten p
  stk := S.R_stack p
  mx := S.R_mix p

abbrev dummy : Fiber S where
  Y := S.X
  R x := x
  solar := { size _ := rfl, dist_le _ _ := le_rfl, shift _ _ := rfl }
  mono h := h
  act _ _ := rfl
  ten _ _ := rfl
  stk _ _ := rfl
  mx _ _ _ := rfl

def fiber (p : P) : Fiber S :=
  if h : active p then original S ⟨p,h⟩ else dummy S


lemma fiber_eq (p : Subtype active) :
    fiber S p = original S p := dite_eq_left p.property

section
variable {S} {u v : Fiber S} {A : S.F}

/-- Transport of a point across fibers. -/
def castEmb (h : u = v) : Emb u.Y v.Y :=
  h ▸ Emb.refl u.Y

lemma castEmb_R (h : u = v) (x : S.X A) : castEmb h (u.R x) = v.R x := by
  cases h; rfl

private lemma castEmb_charge (h : u = v) (x : S.X A) (z : u.Y A) :
    charge u.R x z = charge v.R x (castEmb h z) := by
  cases h; rfl

end

abbrev bare : Bare ν where
  F := S.F
  pos := pos
  X := S.X
  Y p := (fiber S p).Y
  R p := (fiber S p).R
  solar p := (fiber S p).solar
  R_act p := (fiber S p).act
  R_ten p := (fiber S p).ten
  R_stack p := (fiber S p).stk
  R_mix p := (fiber S p).mx


theorem aug_ok {A : S.F} (s : Finset P) (z : ∀ p, (bare pos S).Y p A) :
    BTCost (aug ν (bare pos S).R S.h s z (0 : S.X A)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ p ∈ s, active p
    · let w (p : Subtype active) : S.Y p A := castEmb (fiber_eq S p) (z p)
      have e : aug ν (bare pos S).R S.h s z (0 : S.X A) =
          aug (fun p : Subtype active => ν p) S.R S.h (s.subtype active) w 0 := by
        funext x
        have e : ∑ p ∈ s, ν p * charge ((bare pos S).R p) x (z p) =
            ∑ p ∈ s.subtype active, ν p * charge (S.R p) x (w p) := by
          have e := Finset.sum_subtype_eq_sum_filter (s := s) (p := active)
            (fun p => ν p * charge ((bare pos S).R p) x (z p))
          rw [Finset.filter_true_of_mem h] at e
          rw [← e]
          exact Finset.sum_congr rfl fun p _ =>
            congrArg _ (castEmb_charge (fiber_eq S p) x (z p))
        unfold aug reward
        rw [e]
      rw [e]
      exact S.arith.aug_bt ..
    · push Not at h
      obtain ⟨p,hp,np⟩ := h
      have ef : fiber S p = dummy S := dite_eq_right np
      let y : S.X A := castEmb ef (z p)
      have e : aug ν (bare pos S).R S.h s z (0 : S.X A) = fun x =>
          aug ν (bare pos S).R S.h (s.erase p) z 0 x + ↑(-pair x (dil (ν p) y) : ℝ) := by
        funext x
        have eq : charge ((bare pos S).R p) x (z p) = pair x y :=
          (castEmb_charge ef x (z p)).trans (charge_id x y)
        unfold aug reward
        rw [← s.sum_erase_add _ hp, eq, pair_dil_right (pos p).le, ← add_assoc,
          neg_add, WithTop.coe_add, add_assoc]
      rw [e]
      exact (ih _ (Finset.erase_ssubset hp)).add (btCost_neg_pair _)


/-- Pad by dummy places. -/
@[instance_reducible] def stage : Stage ν where
  toBare := bare pos S
  h := S.h
  isHeight := {
    arith := {
      weights p := (pos p).le
      solar := (bare pos S).solar
      nonneg := S.arith.nonneg
      anchor := S.arith.anchor
      homog := @S.arith.homog
      lsc := S.arith.lsc
      aug_convex s z := (aug_ok pos S s z).convex
      mono p := (fiber S p).mono
      aug_submod s z := (aug_ok pos S s z).submod
    }
    h_act := S.isHeight.h_act
    h_ten := S.isHeight.h_ten
    h_stack := S.isHeight.h_stack
    h_mix := S.isHeight.h_mix
  }

/-- Point transport for an existing place. -/
def embed (p : Subtype active) : Emb (S.Y p) ((stage pos S).Y p) :=
  castEmb (fiber_eq S p).symm

lemma embed_R (p : Subtype active) {A} (x : S.X A) :
    embed pos S p (S.R p x) = (stage pos S).R p x :=
  castEmb_R (fiber_eq S p).symm x


section
variable {S} {s : Scale} {ok : ℝ → Prop} (a : Tempered s S ok)

/-- Local anchors in one fiber. -/
structure LocalAnchors (u : Fiber S) where
  pt (A : Reg s) (t : ℝ) : u.Y (a.r A)
  laws : AnchorLaws a.r pt ok
  solar (A : Reg s) {t} (ht : ok t) : u.R (a.gen A t) = pt A t

def LocalAnchors.cast {a : Tempered s S ok} {u v : Fiber S}
    (h : u = v) (c : LocalAnchors a u) : LocalAnchors a v :=
  h ▸ c

lemma LocalAnchors.cast_pt {a : Tempered s S ok} {u v : Fiber S}
    (h : u = v) (c : LocalAnchors a u) (A t) :
    (c.cast h).pt A t = castEmb h (c.pt A t) := by
  cases h; rfl

def newLocal (p : P) : LocalAnchors a (fiber S p) :=
  if h : active p then
    let q : Subtype active := ⟨p, h⟩
    let old : LocalAnchors a (original S q) := ⟨a.loc q, a.loc_laws q, a.solar q⟩
    old.cast (fiber_eq S q).symm
  else
    let orig : LocalAnchors a (dummy S) := ⟨a.gen, a.gen_laws, fun _ _ _ => rfl⟩
    orig.cast (show fiber S p = dummy S from dite_eq_right h).symm

/-- Extend anchors to the padded stage, definitionally the same at
the generic fiber. -/
@[instance_reducible] def anchors : Tempered s (stage pos S) ok where
  r := a.r
  gen := a.gen
  loc p := (newLocal a p).pt
  gen_laws := a.gen_laws
  loc_laws p := (newLocal a p).laws
  solar p := (newLocal a p).solar
  clean := a.clean

lemma embed_loc (p : Subtype active) (A t) :
    embed pos S p (a.loc p A t) = (anchors pos a).loc p A t := by
  change _ = (newLocal a p).pt A t
  rw [newLocal, dite_eq_left p.property]
  symm
  exact LocalAnchors.cast_pt ..

end

theorem productive {S} {K : Type} [Field K] (v : P → K → ℝ)
    {D₀ : ℕ → ℕ}
    (h : Productive K (fun p : Subtype active => v p) (fun _ => True) D₀ S) :
    Productive K v active D₀ (stage pos S) where
  windows := {
    gen := h.windows.gen
    loc p := by
      change (fiber S p).Y.Windows
      by_cases hp : active p
      · rw [fiber, dite_eq_left hp]
        exact h.windows.loc _
      · rw [fiber, dite_eq_right hp]
        exact h.windows.gen
  }
  sep := h.sep
  graph := by
    intro r hr
    obtain ⟨w⟩ := h.graph r hr
    refine ⟨{ w with spec := ?_ }⟩
    intro p I n c c' d t hp hc ht hlt
    let q : Subtype active := ⟨p, hp⟩
    rw [← embed_R pos S q, ← embed_R pos S q]
    rw [w.spec q c c' d t trivial hc ht hlt]

end OAI.NumberTheory.BSD.RADCOM.C02.Padding
