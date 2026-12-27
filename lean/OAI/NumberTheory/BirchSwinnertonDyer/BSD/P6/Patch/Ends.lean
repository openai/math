module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Cross

/-!
# Actual divisibility

* Two-column voyage, hence the rank-two case.
* With transvection, crossing a tape of cost zero by a derivative.
* One-column voyage for latch; or for Tate via the trick.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common Brand Function
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

section

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Finset Primes} {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p}
    {P : Primes → Polynomial ℤ_[p]} {z : Γ → ι → Λ p}

/-! ## The two-column voyage -/

variable (euler : Euler S ρ τ z)
    (dim : Fintype.card ι = 2) (frame : Frame S ρ P (sign τ))
    (v : ι → ℤ_[p]) (hv : (sign τ : ℤ_[p]) • act (ρ qbarConj) v = v)

private theorem post_project {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℤ_[p] R] [Algebra ℤ_[p] A]
    {σ : RepMat G ι R} {σ' : RepMat G ι A}
    (f : R →+* A) (hf : ∀ r, f (algebraMap ℤ_[p] R r) = algebraMap _ _ r)
    (h : pushM f σ = σ') (g : G) (i : ι) :
    f (post σ (algebraMap ℤ_[p] R ∘ v) g i) = post σ' (algebraMap ℤ_[p] A ∘ v) g i := by
  let F : R →ₛₗ[f] A := { f.toAddMonoidHom with map_smul' := map_mul f }
  change (F ∘ _) i = _
  rw [map_postₛₗ, h,
    show F ∘ (algebraMap ℤ_[p] R ∘ v) = algebraMap ℤ_[p] A ∘ v from funext fun _ => hf _]

/-- The two-column voyage of a Betti vector and an Euler family. -/
def Euler.duo : Voyage S ρ τ P (Fin 2) where
  frame := frame
  size := by rw [dim, Fintype.card_fin]
  cols m :=
    ![uncurry (post (sail ρ τ m) (algebraMap ℤ_[p] (Board p m) ∘ v)), uncurry (euler.seed m)]
  primal {m} hm i := by
    fin_cases i
    · refine ⟨(frame.sail hm).post _, ?_⟩
      change post _ _ mirror = 0
      exact sub_eq_zero.mpr (sail_fixed ρ τ m v hv)
    · exact euler.seed_primal hm frame.ready.continuous
  norm {m n} hn e u := by
    simp [uncurry, wedge_fin_two, euler.dropTo_seed hn frame.ready.continuous e,
      post_project v _ (dropTo_algebraMap p e) (dropTo_sail ρ τ e)]
    ring


private lemma lead_triv {g : Γ} (h : g ∈ (commutator Γ).topologicalClosure) :
    lead ρ τ g = (algebraMap ℤ_[p] (Λ p)).mapMatrix (ρ g) := by
  have hg : κ p g = 1 := closedComm_le (κ_continuous p) h
  rw [lead_apply,wind_apply,gal_apply,(Units.ext hg : cyc ℚ p g = 1),map_one,
    Units.val_one,one_smul]
  rfl

include dim frame in
lemma Rake.window (vert : Vertical ρ (sign τ)) (r : Rake ρ) :
    ∃ i j, Window S ρ τ P i j := by
  obtain ⟨c,hc,rc⟩ := r.central
  obtain ⟨i,j,ne,g,hg,rg⟩ := r.shear
  refine ⟨i,j,frame,vert,r.odd,
    ⟨c,by rw [lead_triv hc,rc,map_neg,map_one]⟩,g,hg,?_⟩
  rw [lead_triv hg,rg]
  exact (Stroke.shear dim ne).map _

include dim frame hv euler in
theorem Euler.duo_rake (vert : Vertical ρ (sign τ)) (rake : Rake ρ)
    {D : Screen (Λ p) (Γ × ι)} (model : Model S (lead ρ τ) D) :
    ∃ a, D.Credit
      ![uncurry (post (lead ρ τ) (algebraMap ℤ_[p] (Λ p) ∘ v)),
        uncurry (product S P (algebraMap ℤ_[p] (Λ p)) (wind τ) • z)] a := by
  obtain ⟨i,j,h⟩ := rake.window dim frame vert
  apply h.cross model (euler.duo dim frame v hv)
  · intro l
    fin_cases l
    · exact (model.rel _).mpr (frame.ready.lead_post τ frame.mem v hv)
    · exact (model.rel _).mpr (euler.relative.smul _)
  rintro ne c ⟨l,n⟩
  let x := post (lead ρ τ) (algebraMap ℤ_[p] (Λ p) ∘ v)
  have zf : x (blur c.F) j = 0 := by
    simpa only [x,post,sub_act,one_act,Pilot.F] using c.stroke.act_sub (algebraMap ℤ_[p] (Λ p) ∘ v)
  have nz : product S P (algebraMap ℤ_[p] _) (wind τ) * z (blur c.F) j ≠ 0 := by
    fin_cases l
    · exact (n zf).elim
    · exact n
  obtain ⟨g,k,ng⟩ : ∃ g k, x (blur g) k ≠ 0 := by
    by_contra! ho
    have oo (g k) := ho (still g) k
    simp only [blur_still,x] at oo
    apply ne; funext u; simp [wedge_fin_two,uncurry,oo,-PowerSeries.algebraMap_eq]
  obtain ⟨b,hb,der⟩ := c.singular_derivative euler frame.ready frame.mem
  let u := algebraMap ℤ_[p] (Board p {c.w}) ∘ v
  let y := post (sail ρ τ {c.w}) u
  have tame : y c.T i = c.X * u i := by
    simp [y,post,c.tame,smul_act,add_smul,add_act]
  refine ⟨![(g,k),c.t],![(g,k),c.f],1,rfl,rfl,?_,?_,
    due S P τ {c.w} * (y g k * b - euler.seed {c.w} g k * u i),?_,?_⟩
  · intro k h; fin_cases k; rfl; exact (h rfl).elim
  · simpa [wedge_fin_two,uncurry,Pilot.f,-PowerSeries.algebraMap_eq,show post _ _ = x from rfl,zf]
      using mul_ne_zero ng nz
  · rw [wedge_fin_two]
    change _ * (y g k * euler.seed {c.w} c.T i - euler.seed {c.w} g k * y c.T i) = _
    rw [tame,hb]; ring
  · have low : trimTo p {c.w} (y g k) = x (blur g) k :=
      post_project v _ (trimTo_algebraMap p _) (trimTo_sail ρ τ _) g k
    simp [wedge_fin_two,uncurry,Pilot.f,-PowerSeries.algebraMap_eq,show post _ _ = x from rfl,zf,low,der,
      c.trim_seed euler frame.ready,trimTo_due]
    ring

include dim frame hv euler in
theorem Euler.duo_pay
    (opener : Opener ρ (sign τ))
    {D : Screen (Λ p) (Γ × ι)} (model : Model S (lead ρ τ) D)
    {k : Type} [Field k] (π : Λ p →+* k)
    (vert : (p.val : k) = 0 → Vertical ρ (sign τ)) :
    Pay (till π)
      (wedge
        ![uncurry (post (lead ρ τ) (algebraMap ℤ_[p] (Λ p) ∘ v)),
          uncurry (product S P (algebraMap ℤ_[p] (Λ p)) (wind τ) • z)])
      D.psi := by
  cases opener with
  | rake h r =>
    obtain ⟨a,ha⟩ := euler.duo_rake dim frame v hv h r model
    exact ⟨1,one_mem _,a,fun u => by rw [one_mul]; exact ha u⟩
  | latch latch => ?_
  obtain ⟨F, f⟩ := (frame.sail (Mobile.empty p)).exists_flat
  obtain ⟨c, hc, b, hb⟩ := (euler.duo dim frame v hv).empty latch (π.comp (trimTo p ∅)) vert F f
  suffices ∃ a, D.Credit
      ![uncurry (post (lead ρ τ) (algebraMap ℤ_[p] (Λ p) ∘ v)),
        uncurry ((trimTo p ∅ c * product S P (algebraMap ℤ_[p] (Λ p)) (wind τ)) • z)] a by
    obtain ⟨a, ha⟩ := this
    refine ⟨trimTo p ∅ c, hc, a, fun u => ?_⟩
    rw [← ha]
    simp [wedge_fin_two, uncurry]
    ring
  have low := f.map (trimTo_surjective p ∅)
  rw [trimTo_sail, arena_empty] at low
  have d := model.flat (frame.ready.lead τ frame.mem) frame.mem
  simp_rw [← Screen.credit_fog]
  refine d.credit low (by simp [dim]) (a := trimTo p ∅ b) ?_
  intro u
  rw [F.psi_map, ← map_mul, ← hb]
  simp [wedge_fin_two, uncurry, Euler.duo, euler.seed_init, trimTo_due,
    post_project v _ (trimTo_algebraMap p ∅) (trimTo_sail ρ τ ∅)]
  simp only [post, blurM_apply]
  ring

end

/-! ## The one-column voyage -/

variable {p : Primes} {τ : Branch p} {z : Γ → Unit → Λ p}

section
variable {S : Finset Primes} {ρ : RepMat Γ Unit ℤ_[p]}
    (euler : Euler S ρ τ z) (frame : Frame S ρ (fun _ => 1) (sign τ))

/-- The one-column voyage. -/
def Euler.solo : Voyage S ρ τ (fun _ => 1) (Fin 1) where
  frame := frame
  size := by simp
  cols m _ := uncurry (euler.seed m)
  primal hm _ := euler.seed_primal hm frame.ready.continuous
  norm {m n} hn e u := by
    rw [wedge_unique, wedge_unique]
    exact euler.dropTo_seed hn frame.ready.continuous e _ _

include euler frame in
theorem Euler.one_credit
    (vert : Vertical ρ (sign τ)) (latch : Latch ρ)
    {D : Screen (Λ p) (Γ × Unit)} (model : Model S (lead ρ τ) D) :
    ∃ a, D.Credit ![uncurry z] a := by
  obtain ⟨F, f⟩ := (frame.sail (Mobile.empty p)).exists_flat
  obtain ⟨b, hb⟩ := ((euler.solo frame).empty latch _ (fun _ => vert) F f).integral
  have low := f.map (trimTo_surjective p ∅)
  rw [trimTo_sail, arena_empty] at low
  have d := model.flat (frame.ready.lead τ frame.mem) frame.mem
  simp_rw [← Screen.credit_fog]
  refine d.credit low (by simp) (a := trimTo p ∅ b) ?_
  intro u
  rw [F.psi_map, ← map_mul, ← hb]
  simp [wedge_unique, uncurry, Euler.solo, euler.seed_init, trimTo_due, product]

end

variable (euler : Euler {p} (tate p) τ z) (hp : 3 ≤ p.val) (parity : sign τ = 1)

include parity

private theorem odd_tate : lead (tate p) τ qbarConj = -1 := by
  ext
  simp [lead_apply, wind_conj, parity, tate_entry, κ_conj]

include hp euler

theorem Euler.solo_credit
    {D : Screen (Λ p) (Γ × Unit)} (model : Model {p} (lead (tate p) τ) D) :
    ∃ a, D.Credit ![uncurry z] a := by
  have vertical : Vertical (tate p) (sign τ) := by
    rw [parity, Int.cast_one]
    exact tate_vertical hp
  have frame : Frame {p} (tate p) (fun _ => 1) (sign τ) := by
    rw [parity, Int.cast_one]; exact tate_frame p
  have h : Window {p} (tate p) τ (fun _ => 1) () () :=
    ⟨frame,vertical,hp,⟨qbarConj,odd_tate parity⟩,1,one_mem _,by rw [map_one]; exact Stroke.tiny⟩
  apply h.cross model (euler.solo frame)
  · intro l
    fin_cases l
    exact (model.rel _).mpr euler.relative
  rintro - c ⟨l,n⟩
  obtain ⟨u,hu,der⟩ := c.singular_derivative euler frame.ready frame.mem
  refine ⟨fun _ => c.t,fun _ => c.f,0,rfl,rfl,by simp,?_,u,?_,?_⟩
  · rw [wedge_unique]; fin_cases l; exact n
  · rw [due_singleton,one_mul,wedge_unique]; exact hu
  · rw [wedge_unique]; exact der

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
