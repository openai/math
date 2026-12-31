module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Across
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cross
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Stupid

/-! # Comparing cross product to that on raw forms -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory FCx

variable {K L : Type} [Field K] [Field L] {σ : K →+* L}
    (X : Over (spec K)) {Y Z : Over (spec L)}

def bare : FCx K := stupid (roof full X.hom)

lemma bare_stupid : (bare X).Stupid := stupid_stupid _

lemma res_stupid (σ : K →+* L) (Y : Over (spec L)) :
    ((bare Y).res σ).Stupid :=
  fun i => bare_stupid Y i

def step (p) :=
  ((down K (full_tail p)).app X.hom)

lemma flag_step {p i} (x : (bare X).X i) :
    x ∈ ((bare X).flag i).F p ↔ ∃ a, (step X p).f i a = x := by
  rw [bare_stupid X i]
  constructor
  · rintro (l|rfl)
    · exact down_surj X.hom (full_tail p) l x
    · exact ⟨0,map_zero _⟩
  · rintro ⟨a,rfl⟩
    by_cases h : a = 0
    · exact .inr (by rw [h,map_zero]; rfl)
    · exact .inl (active_on X.hom h).1

def climb : (bare X).Hom (total X) where
  f := (aug full X).term
  flag i := by
    intro p x hx
    obtain ⟨x,rfl⟩ := (flag_step X x).mp hx
    exact ⟨_,(aug_down (full_tail p) x).symm⟩
  comm := (aug full X).f.comm

def bottom (p) : (roof (tail p) X.hom).cx.Hom ((bare X).fil p) where
  f i := ((step X p).f i).codRestrict _ fun _ => (flag_step X _).mpr ⟨_,rfl⟩
  comm i x := Subtype.ext ((step X p).comm i x)

lemma bottom_qi (p) : (bottom X p).QI :=
  Cx.Hom.qi_of_bijective _ fun _ => ⟨fun _ _ h =>
    down_inj X.hom (full_tail p) (fun _ => trivial) (congrArg Subtype.val h),
    fun y => ((flag_step X _).mp y.2).imp fun _ => Subtype.ext⟩

lemma climb_good (h : ∀ p, (aug (tail p) X).f.QI) : (climb X).Good := by
  intro p
  have e : ((climb X).fil p).comp (bottom X p) =
      (tailMap X p).comp (aug (tail p) X).f := by
    ext i x; exact Subtype.ext (aug_down (full_tail p) x)
  apply (bottom_qi X p).of_comp'
  rw [e]
  exact (Cx.Hom.qi_of_bijective _ (tailMap_bij X p)).comp (h p)

variable {X}

def low (a : Skew σ Z X) : (bare X).Hom ((bare Z).res σ) where
  f i := { (across full σ a.f a.w).f i with map_smul' := across_smul σ a.f a.w }
  flag i := (bare_stupid X i).maps fun _ => (res_stupid σ Z i).mpr (.inl le_rfl)
  comm := (across full σ a.f a.w).comm

def lowY (b : Z ⟶ Y) : (bare Y).Hom (bare Z) :=
  low (σ:=.id L) (Z:=Z) ⟨b.left,Over.w b⟩

def inside (a : Skew σ Z X) (b : Z ⟶ Y) :
    (bare X).Pair ((bare Y).res σ) ((bare Z).res σ) :=
  ((stupidPair (braid Z.hom)).res σ).pre (low a) ((lowY b).res σ)

lemma stair (a : Skew σ Z X) (b : Z ⟶ Y) :
    ((climb Z).res σ).comp (inside a b).desc =
      (cross a b).desc.comp ((climb X).tensor ((climb Y).res σ)) := by
  apply eq_tensor
  intro n i j e x y
  simp only [Hom.comp,LinearMap.comp_apply,tensor_pure,Pair.desc_pure]
  refine (braid_aug (X:=Z) e ((low a).f i x) ((lowY b).f j y)).trans ?_
  exact congrArg₂ (fun u v => (cupChain (self full) Z).term e u v)
    (across_aug σ a.f a.w x)
    (across_aug (X:=Y) (Y:=Z) (.id L) b.left (Over.w b) y)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
