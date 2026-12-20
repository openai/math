module

public import OAI.NumberTheory.BSD.Cat.Seed
public import OAI.NumberTheory.BSD.Cat.FunDefs

/-!
# Extending length from generators

Given consistent lengths on subobjects of the generators, extend to
length on all objects, using subquotient presentations. For consistency
it suffices to assume rank-nullity against seed projections; we state
this with rank-nullity for seed wires.

This is a device for reweighting a Stage: one can combine it with
`OAI.NumberTheory.ShaFiniteness.Stage.Slice` (all objects, weight from this extension).
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model

open Function
open Stage.Obj (Cut)
open Stage.Obj.Hom

variable {S : AddSeed} {C : Stage} {M : S.Model C}

public structure Pricing (M : S.Model C) where
  wt {A} (U : (M.obj A).Cut) : ℝ
  bot (A) : wt (⊥ : (M.obj A).Cut) = 0
  mono {A} : Monotone (wt (A := A))
  rank {A B : S.Obj} (f : A ⟶ₚ B) (U : (M.obj A).Cut) :
    wt ((M.map f).map U) + wt (U ⊓ (M.map f).ker) = wt U

namespace Pricing
variable (P : M.Pricing) {X Y Z V W : C.Obj} {A B : S.Obj}

/-- Price for a span presentation
`X ←q— V —m→ M.obj A` with q surjective and ker m ≤ ker q.
Then X is the subquotient represented by (range m)/(m(ker q)). -/
def price (m : V ⟶ₒ M.obj A) (q : V ⟶ₒ X) :=
  P.wt m.range - P.wt (m.map q.ker)

theorem pre (m : V ⟶ₒ M.obj A) (q : V ⟶ₒ X)
    (p : W ⟶ₒ V) (hp : Surjective p) :
    P.price (m.comp p) (q.comp p) = P.price m q := by
  unfold price
  rw [← (m.comp p).map_top, comp_map, comp_map, p.map_top, range_eq_top.mpr hp,
    map_top, show (q.comp p).ker = p.comap q.ker from rfl,
    map_comap_of_surjective hp]

theorem post (m : V ⟶ₒ M.obj A) (q : V ⟶ₒ X)
    (f : A ⟶ₚ B) (h : ((M.map f).comp m).ker ≤ q.ker) :
    P.price m q = P.price ((M.map f).comp m) q := by
  have e : m.range ⊓ (M.map f).ker = m.map q.ker ⊓ (M.map f).ker := by
    refine le_antisymm (le_inf ?_ inf_le_right) (inf_le_inf_right _ (m.map_mono le_top))
    intro x hx
    obtain ⟨v,rfl⟩ := mem_range.mp hx.1
    exact m.map_mem (h hx.2)
  unfold price
  rw [← P.rank f, ← P.rank f (m.map q.ker), e, add_sub_add_right_eq_sub,
    ← map_top ((M.map f).comp m), comp_map, comp_map, map_top]

theorem same_domain (m : V ⟶ₒ M.obj A) (n : V ⟶ₒ M.obj B) (q : V ⟶ₒ X)
    (h : m.ker ≤ q.ker) (k : n.ker ≤ q.ker) :
    P.price m q = P.price n q := by
  let i := M.prodIso A B
  let t := i.symm.hom.comp (m.prod n)
  have e (v) : i (t v) = (m v, n v) := i.apply_symm_apply _
  have l : (M.map (S.fst A B)).comp t = m :=
    Stage.Obj.Hom.ext (fun v => congrArg Prod.fst (e v))
  have r : (M.map (S.snd A B)).comp t = n :=
    Stage.Obj.Hom.ext (fun v => congrArg Prod.snd (e v))
  rw [← l] at h ⊢
  rw [← r] at k ⊢
  rw [← P.post t q _ h, ← P.post t q _ k]

theorem pullback (q : V ⟶ₒ X) (r : W ⟶ₒ X) :
    ∃ (T : C.Obj) (a : T ⟶ₒ V) (b : T ⟶ₒ W), q.comp a = r.comp b ∧
      ∀ v w, q v = r w → ∃ t, a t = v ∧ b t = w := by
  let h := (q.comp (V.fst W)).isHom.eq (r.comp (V.snd W)).isHom
  exact ⟨_, (V.fst W).comp h.cut.incl, (V.snd W).comp h.cut.incl,
    Stage.Obj.Hom.ext (fun t => t.property), fun v w e => ⟨⟨(v,w), e⟩, rfl, rfl⟩⟩

/-- Independence of price, by passing to the common refinement. -/
theorem unique (m : V ⟶ₒ M.obj A) (q : V ⟶ₒ X) (hq : Surjective q) (h : m.ker ≤ q.ker)
    (n : W ⟶ₒ M.obj B) (r : W ⟶ₒ X) (hr : Surjective r) (k : n.ker ≤ r.ker) :
    P.price m q = P.price n r := by
  obtain ⟨T,a,b,e,p⟩ := pullback q r
  have ha : Surjective a := by
    intro v
    obtain ⟨w,hw⟩ := hr (q v)
    obtain ⟨t,ht,_⟩ := p v w hw.symm
    exact ⟨t,ht⟩
  have hb : Surjective b := by
    intro w
    obtain ⟨v,hv⟩ := hq (r w)
    obtain ⟨t,_,ht⟩ := p v w hv
    exact ⟨t,ht⟩
  rw [← P.pre m q a ha, ← P.pre n r b hb, e]
  apply P.same_domain
  · rw [← e]
    exact a.comap_mono h
  · exact b.comap_mono k

theorem exists_span (gen : M.Generates) (X : C.Obj) :
    ∃ (A : S.Obj) (V : C.Obj) (m : V ⟶ₒ M.obj A) (q : V ⟶ₒ X),
      Surjective q ∧ m.ker ≤ q.ker := by
  obtain ⟨A,D,N,_,⟨i⟩⟩ := gen X
  exact ⟨A, _, N.incl, i.hom.comp (D.cls N), i.surjective.comp (D.cls_surjective _),
    by rw [Cut.ker_incl]; exact bot_le⟩

/-- Extend pricing to a nonnegative additive length. -/
public theorem extend (gen : M.Generates) :
    ∃ L : C.Obj → ℝ, (∀ X, 0 ≤ L X) ∧
      (∀ ⦃X Y Z : C.Obj⦄ ⦃f : X ⟶ₒ Y⦄ ⦃g : Y ⟶ₒ Z⦄, f.Short g → L X + L Z = L Y) ∧
      (∀ (A) (U : (M.obj A).Cut), L U.sub = P.wt U) := by
  have chosen (X : C.Obj) : ∃ l, ∀ ⦃A : S.Obj⦄ ⦃V : C.Obj⦄
      (m : V ⟶ₒ M.obj A) (q : V ⟶ₒ X), Surjective q → m.ker ≤ q.ker → l = P.price m q := by
    obtain ⟨A,V,m,q,hq,h⟩ := exists_span gen X
    exact ⟨_, fun _ _ => P.unique m q hq h⟩
  choose L span using chosen
  refine ⟨L, ?_, ?short, ?extendsPrice⟩
  · intro X
    obtain ⟨A,V,m,q,hq,h⟩ := exists_span gen X
    rw [span X m q hq h]
    exact sub_nonneg.mpr (P.mono (m.map_mono le_top))
  case extendsPrice =>
    intro A U
    have ker : U.sub.id.ker = ⊥ := ker_eq_bot.mpr injective_id
    rw [span _ U.incl U.sub.id surjective_id (by rw [Cut.ker_incl, ker]),
      price, Cut.range_incl, ker, map_bot, P.bot, sub_zero]
  case short =>
    intro X Y Z f g hseq
    obtain ⟨inj, (ex : f.range = g.ker), sur⟩ := hseq
    obtain ⟨A,V,m,q,hq,h⟩ := exists_span gen Y
    have hz : m.ker ≤ (g.comp q).ker := h.trans (q.comap_mono (show ⊥ ≤ g.ker from bot_le))
    rw [span Y m q hq h, span Z m (g.comp q) (sur.comp hq) hz]

    -- Pull back the presentation along f.
    obtain ⟨T,a,b,e,p⟩ := pullback q f
    have eq (t) : q (a t) = f (b t) := DFunLike.congr_fun e t
    have hb : Surjective b := by
      intro x
      obtain ⟨v,hv⟩ := hq (f x)
      obtain ⟨t,_,ht⟩ := p v x hv
      exact ⟨t,ht⟩
    have kb : b.ker = a.comap q.ker := by
      change b.ker = (q.comp a).ker
      rw [e]
      change b.comap ⊥ = b.comap f.ker
      rw [ker_eq_bot.mpr inj]
    have hx : (m.comp a).ker ≤ b.ker := kb.symm ▸ a.comap_mono h
    rw [span X (m.comp a) b hb hx]

    have ra : a.range = (g.comp q).ker := by
      ext v
      change v ∈ a.range ↔ q v ∈ g.ker
      rw [← ex, mem_range, mem_range]
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨b t,(eq t).symm⟩
      · rintro ⟨x,hx⟩
        obtain ⟨t,ht,_⟩ := p v x hx.symm
        exact ⟨t,ht⟩
    have ka : a.map b.ker = q.ker := by
      rw [kb, map_comap, ra]
      exact inf_eq_right.mpr (q.comap_mono (show ⊥ ≤ g.ker from bot_le))
    unfold price
    rw [← map_top, comp_map, comp_map, map_top, ra, ka]
    exact sub_add_sub_cancel' _ _ _

end ShaFiniteness.AddSeed.Model.Pricing
