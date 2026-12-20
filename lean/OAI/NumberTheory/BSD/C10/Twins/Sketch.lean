module
public import OAI.NumberTheory.BSD.C10.Twins.Device.Located
public import OAI.NumberTheory.BSD.C11.A.Twin.Prefix
public import OAI.NumberTheory.BSD.C10.Shadow.Defs
public import OAI.NumberTheory.BSD.Cat.Link
import OAI.NumberTheory.BSD.Central.Nearest.Attain
import OAI.NumberTheory.BSD.Cat.ScaleDefs
import OAI.NumberTheory.BSD.C10.Shadow.Strict

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open HeckeWeil.AR ShaFiniteness Stage

variable {A B : Stage} [B.Full] {F : AddFun A B}
variable {X : A.Obj} {Y : B.Obj}
variable {g : F.Link X Y} {δ : Y.Cut → ℝ} {D : Degree Y.Cut}

theorem Located.strictBetween (h : Located g δ D)
    (hδ : Continuous δ) (hD : D.Closed)
    {a b : X.Cut} (ha : D.reg (g.cut a)) (hab : g.cut a ≤ g.cut b) (hb : D.reg (g.cut b))
    (s : ℝ) :
    δ (D.strictBetween (g.cut a) (g.cut b) s) =
      g.defect (D.strictBetween (g.cut a) (g.cut b) s) := by
  let T := {U | δ U = g.defect U}
  have hT : IsClosed T := isClosed_eq hδ g.continuous_defect
  change _ ∈ T
  rw [← hT.closure_eq]
  refine strictBetween_mem_closure hD ha hab hb (fun t R _ _ => ?_) _
  obtain ⟨U,hr,hu,he⟩ := h t (Penalty.one R a + Penalty.one R b)
  exact ⟨U,hu,hr,by simpa only [Penalty.add_push, Penalty.one_push] using he⟩

/-- With `T` the template cuts in the source. -/
theorem Located.sketch [A.Full] [F.Exact] [F.Vol]
    {H V : Degree Y.Cut} {D : Degree X.Cut} {T : Set X.Cut}
    (h : Located g δ V) (hδ : Continuous δ)
    (hH : H.Closed) (hV : V.Closed)
    (rh : ∀ x, D.reg x → H.reg (g.cut x))
    (rv : ∀ x, D.reg x → V.reg (g.cut x))
    (ht : ∀ x, D.reg x → x ∈ closure T)
    (hs : ∀ x ∈ T, ∀ y ∈ T, ∀ t l R : ℝ, 0 < l → l < t → 0 < R →
      let p := Penalty.one R (g.cut x) + Penalty.one R (g.cut y)
      ∀ d, (∀ z, D.reg z → d ≤ sh H.pressure len t l p (g.cut z)) →
        ∀ c, d ≤ sh H.pressure len t l p (g.cut c) + sh V.pressure len t l p (g.cut c)) :
    C11.Sketch D.reg g.cut δ H V := by
  intro a b ha hb hab s P Q ε hε
  have lt := g.cut_mono hab
  have hh := readsDistance_strictBetween hH (rh _ ha) lt (rh _ hb) s
  have hv := readsDistance_strictBetween hV (rv _ ha) lt (rv _ hb) s
  have eq : δ Q = g.defect Q := h.strictBetween hδ hV (rv _ ha) lt (rv _ hb) s
  obtain ⟨c,hc⟩ := g.exists_defect Q
  have hi : Isometry g.cut := Isometry.of_dist_eq fun u v =>
    congrArg₂ (· + ·) (g.gap_cut u v) (g.gap_cut v u)
  obtain ⟨_, ⟨z,hz,rfl⟩, h₁, h₂, hdist⟩ := hh.compare hv
    (S := g.cut '' {u | D.reg u}) (T := g.cut '' T) (C := g.cut c)
    (image_closure_subset_closure_image hi.continuous ⟨_, ht _ ha, rfl⟩)
    (image_closure_subset_closure_image hi.continuous ⟨_, ht _ hb, rfl⟩)
    (by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨_, D.reg_inf (D.reg_sup hz ha) hb, by rw [g.cut_inf, g.cut_sup]⟩)
    (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t l R hl hlt hR _ d hd
      exact hs _ hx _ hy t l R hl hlt hR d (fun z hz => hd _ ⟨z,hz,rfl⟩) c)
    hε
  have := F.faithful_of_vol
  refine ⟨z,hz,g.cut_le_cut.mp h₁,g.cut_le_cut.mp h₂,?_⟩
  rw [dist_comm, eq, ← hc, dist_comm (g.cut c), two_mul, ← add_assoc]
  exact hdist.trans (add_le_add (add_le_add (dist_triangle P Q _) le_rfl) le_rfl)

end OAI.NumberTheory.BSD.C10
