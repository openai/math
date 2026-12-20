module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Torsion
import OAI.NumberTheory.Transcendence.Geo.Topos.Quotient

/-! # Splitting and torsion lemmas for short exact sequences -/

public section

open Function

namespace OAI.NumberTheory.Transcendence.AbSh.ShortExact

variable {S : Site} {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh S}
  {f : A.Hom B} {g : B.Hom C}


lemma exists_factor (h : ShortExact f g) (u : B.Hom D) (hu : u.comp f = 0) :
    ∃ v : C.Hom D, v.comp g = u := by
  have fact p : ∃ v : C.stalk p →+ D.stalk p, v.comp (g.app p) = u.app p := by
    have e : (g.app p).ker ≤ (u.app p).ker := by
      intro x hx
      obtain ⟨y,rfl⟩ := (h.exact p x).mp hx
      exact congrArg (fun k => k.app p y) hu
    obtain ⟨v,hv⟩ := ((g.app p).liftOfSurjective (h.surj p)).symm.surjective ⟨_,e⟩
    exact ⟨v,congrArg Subtype.val hv⟩
  choose v hv using fact
  refine ⟨⟨v,g.map.of_surjective h.surj ?_⟩,Hom.app_injective (funext hv)⟩
  simpa only [← hv] using! u.map


lemma split_of_retract (h : ShortExact f g) (r : B.Hom A) (hr : r.comp f = .id _) :
    ∃ s : C.Hom B, g.comp s = .id _ := by
  obtain ⟨s,hs⟩ := h.exists_factor (Hom.id _ - f.comp r) (by
    ext p x
    have : r.app p (f.app p x) = x := congrArg (fun u => u.app p x) hr
    simp [this])
  refine ⟨s,?_⟩
  ext p x
  obtain ⟨y,rfl⟩ := h.surj p x
  have e : s.app p (g.app p y) = y - f.app p (r.app p y) := congrArg (fun u => u.app p y) hs
  change g.app p (s.app p (g.app p y)) = _
  rw [e,map_sub,(h.exact p).apply_apply_eq_zero,sub_zero]; rfl

lemma torsion (h : ShortExact f g) (n : ℕ)
    (hn : ∀ p, Surjective ((n • Hom.id A).app p)) :
    ShortExact (f.torsion n) (g.torsion n) where
  inj p _ _ e := Subtype.ext (h.inj p (congrArg Subtype.val e))
  exact p x := by
    constructor
    · intro hx
      obtain ⟨a,ha⟩ := (h.exact p x.val).mp (congrArg Subtype.val hx)
      refine ⟨⟨a,show n • a = 0 from h.inj p ?_⟩,Subtype.ext ha⟩
      rw [map_nsmul,ha,map_zero]
      exact x.property
    · rintro ⟨a,rfl⟩
      exact Subtype.ext ((h.exact p).apply_apply_eq_zero a.val)
  surj p x := by
    obtain ⟨y,hy⟩ := h.surj p x.val

    obtain ⟨a,ha⟩ := (h.exact p (n • y)).mp (by rw [map_nsmul,hy]; exact x.property)
    obtain ⟨b,hb⟩ := hn p a
    change n • b = a at hb
    have e : n • (y - f.app p b) = 0 := by rw [smul_sub,← map_nsmul,hb,ha,sub_self]
    refine ⟨⟨_,e⟩,Subtype.ext (show g.app p (y - f.app p b) = _ from ?_)⟩
    rw [map_sub,hy,(h.exact p).apply_apply_eq_zero,sub_zero]

end OAI.NumberTheory.Transcendence.AbSh.ShortExact
