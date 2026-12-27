module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Machine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Grow

/-!
Identity configuration for a programmable worker.

Choose identical labelings of rail sockets for every endpoint; use every
external rail. Program for packet equality of opposite local rails.
Idle tasks only; cables all zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex

open Function Fintype Plate
open scoped Classical

set_option synthInstance.maxSize 8192
variable {p : Params}

/-! Some socket utilities. -/

def fromLabel (x : p.Rails) (e : p.EndPt) (lab : p.Label) : p.Bundle :=
  fun l ↦ p.pack fun o ↦
    match p.readLabel lab with
    | none => false
    | some b => x e.1 e.2 (b,l,o)

lemma fromLabel_zero (x : p.Rails) (e) (lab) (h : lab none = false) :
    fromLabel x e lab = 0 := by
  funext l
  simp [fromLabel, Params.readLabel,h,p.pack_false]

lemma rail_jack (y : p.Assign) l t x u e j :
    jacks y l t x u (.inl (e,j)) = fromLabel x e (p.assignLabel y e (u,j)) :=
  rfl

lemma spool_jack (y y' : p.Assign) l t x u j :
    jacks y l t x u (.inr j) = jacks y' l t x u (.inr j) := by
  cases j <;> rfl

lemma strip_empty (x : Strip p) (h : ∑ l, x.len l = 0) : x = Strip.empty p := by
  funext u
  have a : (x u).fst = 0 := by
    rw [x.total] at h
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp h _ (Finset.mem_univ _)
  exact Strip.word_inj _ _ a (by omega)


lemma Desc.only_idle (r : (Desc.idle p).Rows) (i) : r.val i = Strip.empty p :=
  strip_empty _ (r.property.total i)

/-- Distinct nonzero colors for a small index type. -/
structure Palette (p : Params) (ι : Type) where
  val : ι → Color p
  nonzero (i) : val i ≠ 0
  inj : Injective val

def Palette.make {ι} [Fintype ι] (h : card ι < 2^(2*p.h)) : Palette p ι where
  val i := Fin.castLE h ((Fintype.equivFin ι i).succ)
  nonzero _ := fun e ↦ Nat.succ_ne_zero _ (congrArg Fin.val e)
  inj := (Fin.castLE_injective h).comp ((Fin.succ_injective _).comp (Fintype.equivFin ι).injective)

lemma Palette.extend {ι} (c : Palette p ι) (z : ι → p.Packet) :
    ∃ f : Color p → p.Packet, f 0 = blank p ∧ ∀ i, f (c.val i) = z i :=
  ⟨Function.extend c.val z (fun _ ↦ blank p),
    Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using c.nonzero),
    c.inj.extend_apply _ _⟩

namespace Identity

/-- Rail labelings. -/
structure Cover (y : p.Assign) (r : p.RailQ → p.Label) : Prop where
  uniform (e j) : p.assignLabel y e j = r j
  covers (b) : ∃ j, p.readLabel (r j) = some b

lemma writeLabel (h : p.extCount ≤ 2^(2*p.h)) (b : Fin p.extCount) :
    ∃ l : p.Label, l none = true ∧ p.readLabel l = some b := by
  have n : p.extCount ≤ card (Fin (2*p.h) → Bool) := by simpa

  let code := (equivFin _).symm (Fin.castLE n b)
  refine ⟨fun o ↦ o.elim true code,rfl,?_⟩
  simp [Params.readLabel,Function.comp_def,code]

lemma cover (h : p.extCount ≤ 2^(2*p.h)) : ∃ y : p.Assign, ∃ r, Cover y r := by
  have n : p.extCount ≤ card p.RailQ := by
    rw [card_prod,card_prod,card_fin,card_fin,Binary.card]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  let i : Fin p.extCount → p.RailQ := (equivFin _).symm ∘ Fin.castLE n
  have inj := (equivFin _).symm.injective.comp (Fin.castLE_injective n)
  choose code a b using writeLabel h
  let r := Function.extend i code (fun _ _ ↦ false)
  have active b : r (i b) = code b := inj.extend_apply _ _ _
  have cnt : ∑ j, (r j none).toNat = p.extCount := by
    calc
      _ = ∑ b, (r (i b) none).toNat := by
        symm
        exact Fintype.sum_of_injective i inj _ _ (by
          intro j hj
          unfold r
          rw [extend_apply' _ _ _ hj]
          rfl) (fun _ ↦ rfl)
      _ = _ := by simp [active,a]
  refine ⟨fun u ↦ r u.2.1 u.2.2,r,
    fun e j ↦ by simp [Params.assignLabel,cnt],
    fun k ↦ ⟨i k,by rw [active,b]⟩⟩

def rep : Jack p → Jack p
  | .inl ((i,_),s) => .inl ((i,false),s)
  | .inr j => .inr j

lemma rep2 (j : Jack p) : rep (rep j) = rep j := by cases j <;> rfl

abbrev idle (p : Params) : Layout p := fun _ ↦ Desc.idle p

def empty : Choices (idle p) := fun _ ↦ ⟨_,Desc.idle_lengths⟩

lemma empty_eq (r : Choices (idle p)) : r = empty :=
  funext fun i ↦ Subtype.ext (funext (Desc.only_idle (r i)))

variable (pal : Palette p (Jack p × WordPage p))

def color : Paint p
  | (_,.inl (j,w)) => pal.val (rep j,w)
  | (_,.inr _) => 0

lemma legal (B : p.Worker → Jack p → p.Bundle) (g : Truck p) :
    Legal (color pal) (fun _ ↦ 0) (content (idle p) empty B) g ↔
      g = (fun _ ↦ blank p) ∧ ∀ u j, B u j = B u (rep j) := by
  constructor
  · intro h
    constructor
    · refine funext ?_
      rintro ⟨u,v,i⟩
      exact (h u).zero (.inr (false,v,i)) rfl
    · intro u j
      exact Strip.pinBlock_inj (funext fun w ↦ (h u).mono (.inl (.inl (j,w)))
        (.inl (.inl (rep j,w))) (by simp [projectHere,color,rep2]))
  · rintro ⟨rfl,h⟩ u
    obtain ⟨f,b,e⟩ := pal.extend (fun i ↦ Strip.pinBlock (B u i.1) i.2)
    apply mural_of f b

    rintro ((⟨j,w⟩|⟨s,k⟩)|_)
    · change Strip.pinBlock (B u j) w = f (pal.val _)
      rw [e,h u j]
    · change (Desc.idle p).pack (fun _ ↦ Strip.empty p) k = f 0
      rw [Desc.idle_pack,b]
      rfl
    · exact b.symm

lemma cover_iff {y : p.Assign} {r} (h : Cover y r) (l t x) :
    (∀ u j, jacks y l t x u j = jacks y l t x u (rep j)) ↔
    (∀ i, x i false = x i true) := by
  constructor
  · intro hj i
    ext1
    rename_i e
    rcases e with ⟨b,m,o⟩
    obtain ⟨⟨u,s⟩,a⟩ := h.covers b
    have k := hj u (.inl ((i,true),s))
    simp only [rep,rail_jack,h.uniform] at k
    simpa [a] using congrFun (p.pack.injective (congrFun k.symm m)) o
  · rintro hx u (⟨⟨i,_|_⟩,s⟩|_)
    · rfl
    · funext m; simp [rep,rail_jack,h.uniform,fromLabel,hx]
    · rfl

open Params Filter

theorem identity_cfg (k s c : ℕ) (a : ℚ) (_ha : 0 < a) (ha' : a < 1/10000) :
    ∀ᶠ n in large, let p := Params.mk k a s c n
      ∀ w : p.Kernel, Programmable w →
        ∃ (y : p.Assign) (i : p.Instr), ∀ t x, p.agg w y i t x = railId x := by
  abegin n =>
    intro p w hw
    obtain ⟨y,r,h⟩ := cover (p := p) (by grow [extCount,railRows,tapeRows])
    let pal : Palette p (Jack p × WordPage p) := Palette.make (by
      simp only [Jack,EndPt,Spool,RailLocal,RailBase,TapeLocal,TapeBase,LitLocal,LitBase,
        WordPage,card_prod,card_sum,card_fin,card_bool,Hi,Binary.card]
      grow [railRows,tapeRows,litRows])
    let lut : LUT p := ⟨fun _ _ _ ↦ 1,fun _ _ _ _ ↦ 0,by simp,by simp⟩
    obtain ⟨ins,_,e⟩ := hw lut
    refine ⟨y,ins ((fun _ _ ↦ false),idle p,color pal,fun _ ↦ 0),fun t x ↦ ?_⟩
    rw [e _ _ _ _ _ _ _ (fun i ↦ Desc.idle_valid _), Fintype.sum_eq_single empty]
    · simp only [legal,cover_iff h,ite_and,Fintype.sum_ite_eq']
      simp [weight,Desc.idle_factor,railId]
    · intro r ne; exact (ne (empty_eq r)).elim

end Identity
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex
