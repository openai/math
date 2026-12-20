module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber

/-!
# A low-degree fiber sequence with prescribed local quotients

Input: replace H⁰ of source and target of a cochain map by `X` and
`Q` using a pullback square.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Cx Function
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

variable {S : Cx} {T : Cx}
variable {X Q : Type*} [AddCommGroup X] [AddCommGroup Q]

structure Low (d : S ⟶ₖ T) (loc : X →+ Q) where
  left : S.H 0 →+ X
  right : T.H 0 →+ Q
  comm x : right (d.H 0 x) = loc (left x)
  lift (x : X) (y : T.H 0) : loc x = right y → ∃ s, left s = x ∧ d.H 0 s = y
  zero x : left x = 0 → d.H 0 x = 0 → x = 0
  surj : Surjective right
  neg : Subsingleton (T.H (-1))

namespace Low

variable {d : S ⟶ₖ T} {loc : X →+ Q} (L : Low d loc)

def inc : (fiber d).H 0 →+ X := L.left.comp ((fiber.π d).H 0)

include L in
private lemma inj_proj : Injective ((fiber.π d).H 0) :=
  inj_of_exact_zero ((fiber.les d).left (show -1+1=0 from rfl)) L.neg

lemma inj : Injective L.inc := by
  rw [injective_iff_map_eq_zero]
  intro b h
  apply L.inj_proj
  rw [map_zero]
  exact L.zero _ h (((fiber.les d).mid 0 _).mpr ⟨_,rfl⟩)

lemma exact_inc : Exact L.inc loc := by
  intro x
  constructor
  · intro hx
    obtain ⟨s,rfl,hs⟩ := L.lift x 0 (hx.trans (map_zero _).symm)
    obtain ⟨b,rfl⟩ := ((fiber.les d).mid 0 _).mp hs
    exact ⟨_,rfl⟩
  · rintro ⟨b,rfl⟩
    rw [inc, AddMonoidHom.comp_apply, ← L.comm,
      ((fiber.les d).mid 0 _).mpr ⟨b,rfl⟩, map_zero]

def delta : Q →+ (fiber d).H 1 :=
  L.right.liftOfSurjective L.surj ⟨fiber.δ d rfl, fun y h => by
    obtain ⟨s,_,rfl⟩ := L.lift 0 y ((map_zero _).trans (show L.right y = 0 from h).symm)
    exact ((fiber.les d).right rfl _).mpr ⟨_,rfl⟩⟩

lemma delta_right (y : T.H 0) : L.delta (L.right y) = fiber.δ d (show 0+1=1 from rfl) y := by
  simp [delta]

lemma exact_delta : Exact loc L.delta := by
  intro q
  obtain ⟨y,rfl⟩ := L.surj q
  rw [L.delta_right, (fiber.les d).right]
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,(L.comm _).symm⟩
  · rintro ⟨x,h⟩
    obtain ⟨s,_,rfl⟩ := L.lift x y h
    exact ⟨_,rfl⟩

def out (d : S ⟶ₖ T) : (fiber d).H 1 →+ (d.H 1).ker :=
  ((fiber.π d).H 1).codRestrict _ (fun _ => ((fiber.les d).mid 1 _).mpr ⟨_,rfl⟩)

lemma exact_out : Exact L.delta (out d) := by
  intro z
  rw [Subtype.ext_iff]
  change (fiber.π d).H 1 z = 0 ↔ ∃ q, L.delta q = z
  rw [(fiber.les d).left (show 0+1=1 by rfl), L.surj.exists]
  simp_rw [L.delta_right]
  rfl

lemma out_surj (d : S ⟶ₖ T) : Surjective (out d) := by
  intro x
  obtain ⟨z,h⟩ := ((fiber.les d).mid 1 _).mp x.property
  exact ⟨z,Subtype.ext h⟩

variable {S' : Cx} {T' : Cx} {S₀ : Cx} {T₀ : Cx}

/-- Boundary formula. The source of a degree zero class lifts to
the middle, with mismatch of restrictions given by z below. -/
lemma boundary
    {d' : S' ⟶ₖ T'} {d₀ : S₀ ⟶ₖ T₀}
    {f : S₀ ⟶ₖ S'} {g : S' ⟶ₖ S} {i : T₀ ⟶ₖ T'} {p : T' ⟶ₖ T}
    {hf : d'.comp f = i.comp d₀} {hg : d.comp g = p.comp d'}
    (s : ShortExact (fiber.map f i hf) (fiber.map g p hg))
    (b : (fiber d).H 0) (y : S'.H 0) (z : T₀.H 0)
    (h : L.left (g.H 0 y) = L.inc b) (e : d'.H 0 y = i.H 0 z) :
    -(s.δ (show 0+1=1 from rfl) b) =
      fiber.δ d₀ (show 0+1=1 from rfl) z := by
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  obtain ⟨z,hz,rfl⟩ := cl_surj z
  rw [d'.H_cl hy, i.H_cl hz, cl_eq_cl (hy.map _) (hz.map _)] at e
  obtain ⟨w,hw⟩ := e
  have a : (0:ℤ)+1=1 := rfl
  have k : (fiber.map f i hf).f 1 (fiber.mk 0 z) =
      (fiber d').d a (fiber.mk y w) := by
    apply fiber.ext
    · simpa using (hy.d_zero a).symm
    · change i.f 0 z = d'.f 0 y - T'.d _ w
      rw [hw, sub_sub_cancel]
  have kb : (fiber d).cl ((fiber.map g p hg).f 0 (fiber.mk y w)) = b := by
    apply L.inj
    rw [← h, inc, AddMonoidHom.comp_apply,
      Hom.H_cl _ (s.cycle_g_of_lift a k), g.H_cl hy]
    rfl
  rw [← kb, s.δ_cl a k, ← cl_neg (s.cycle_of_lift a k), fiber.δ_cl a hz]
  congr 1
  exact fiber.ext (by simp) rfl

end Low
end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
