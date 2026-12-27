module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Strong

/-!
# Valid frames

A frame has a port if it is strong for *some* rate. Computations
throughout are valid for **any** witnessing rate. Here we also give
the diagram of sections over all poles (no rate specified).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Wide

universe v
variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
    (X : Raw p C) {r : Rate p}

def Valid : Prop := ∃ r, Strong X r

variable {X}

theorem Strong.valid (h : Strong X r) : Valid X := ⟨_,h⟩

namespace Valid
variable (x : Valid X)

def rate : Rate p := x.choose
theorem spec : Strong X x.rate := x.choose_spec
include x in
theorem sight : SightLaw X.sight := x.spec.toSightLaw

/-- All poles, at one cutoff. -/
def highs (s : p.Plays) (c : ℝ) : PVec p ⥤ C where
  obj := X.high s c
  map _ := X.carry le_rfl ..
  map_id _ := x.spec.carry_id ..
  map_comp {a _ _} f g := by
    by_cases h : x.rate.High s c a
    · exact (x.spec.carry_carry (h.inc f.le) ((h.mono f.le).inc g.le)
        (h.inc (f.le.trans g.le))).symm
    · exact (x.spec.high_out h).eq_of_src ..



variable (s : p.Plays) (c : ℝ) {a b z : PVec p}

include x in
@[reassoc] theorem high_high (ab : a ≤ b) (bz : b ≤ z) :
    X.carry (le_refl s) c a c b ≫ X.carry le_rfl c b c z =
      X.carry le_rfl c a c z :=
  ((x.highs s c).map_comp (homOfLE ab) (homOfLE bz)).symm

include x in
@[reassoc] theorem high_expand (ab : a ≤ b) (v : p.V) {k} (l) (kb : k ≤ -b v) :
    X.carry (le_refl s) c a c b ≫ X.expand s c b v k l kb =
      X.expand s c a v k l (kb.trans (neg_le_neg (ab v))) := by
  by_cases h : x.rate.High s c a
  · exact x.spec.toFrameLaw.carry_expand h ab ..
  · exact (x.spec.high_out h).eq_of_src ..

include x in
@[reassoc] theorem high_see (ab : a ≤ b) (I) :
    X.carry (le_refl s) c a c b ≫ X.see s c b I = X.see s c a I := by
  by_cases h : x.rate.High s c a
  · exact x.spec.toFrameLaw.carry_see (h.inc ab) I
  · exact (x.spec.high_out h).eq_of_src ..

include x in
@[reassoc] theorem expand_scroll (a) (v) {k l k' l'} (hk : k ≤ -a v) (i : k' ≤ k) (j : l' ≤ l) :
    X.expand s c a v k l hk ≫ X.scroll le_rfl v k l k' l' =
      X.expand s c a v k' l' (i.trans hk) := by
  by_cases h : x.rate.High s c a
  · exact x.spec.toFrameLaw.expand_scroll_self h v hk i j
  · exact (x.spec.high_out h).eq_of_src ..


/-- Laurent band system. -/
@[instance_reducible]
def band (v : p.V) : Band C :=
  x.spec.toFrameLaw.band s v

@[simp] theorem band_B (v k l) : (x.band s v).B k l = X.band s v k l := rfl

theorem band_tr (v) {k l k' l'} (i : k' ≤ k) (j : l' ≤ l) :
    (x.band s v).tr i j = X.scroll le_rfl v k l k' l' := rfl

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
