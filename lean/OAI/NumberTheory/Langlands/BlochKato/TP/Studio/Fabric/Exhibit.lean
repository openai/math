module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score.Saturate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loupe

/-!
# Lens presentations of a Fabric
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Lens DC Filter

variable {R D M : Type} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup D] [PartialOrder D]

/-- Presentation of a Fabric by a lifted family. -/
structure Exhibits (F : Fabric R D) (s : Score D) (p : D → Submodule R M)
    (f : T R M ⟶d F.A) : Prop where
  inj : Function.Injective f.f
  w (d) : F.w d = (s.lift (fun u => p (d+u))).map f

/-- A tight presentation reads off every channel separately. -/
structure Reveals (F : Fabric R D) (s : Score D) (p : D → Submodule R M)
    (f : T R M ⟶d F.A) : Prop extends Exhibits F s p f where
  recurs : s.Recurs
  ramp (d) : s.Ramp (fun u => p (d+u))
  tight (d) : s.Tight (fun u => p (d+u))

variable {F : Fabric R D} {s : Score D} {p : D → Submodule R M}
  {f : T R M ⟶d F.A}

lemma Exhibits.mem_w (h : F.Exhibits s p f) (d) (x) :
    f.f x ∈ (F.w d).space ↔ x ∈ (s.lift (fun u => p (d+u))).space := by
  rw [h.w,DC.Sub.map_space,Submodule.mem_map]
  simp [h.inj.eq_iff]

def ash (p : D → Submodule R M) (K : Set D) (d : D) : Submodule R M :=
  ⨆ c ∈ K, ⨆ (_ : 0 ≤ c), p (d-c)

lemma Exhibits.den (h : F.Exhibits s p f) (K) (d) :
    F.den K d = (s.lift (fun u => ash p K (d+u))).map f := by
  apply DC.Sub.space_injective
  simp [Fabric.den,ash,h.w,←sub_add_eq_add_sub,Score.lift_iSup,Submodule.map_iSup]

lemma Exhibits.mem_den (h : F.Exhibits s p f) (K) (d) (x) :
    f.f x ∈ (F.den K d).space ↔ x ∈ (s.lift (fun u => ash p K (d+u))).space := by
  rw [h.den,DC.Sub.map_space,Submodule.mem_map]
  simp [h.inj.eq_iff]

lemma Exhibits.late (h : F.Exhibits s p f) {d} {x} (hx : x ∈ (F.w d).space) :
    ∀ᶠ n in atTop, ∃ y, f.f (burst R M n y) = x := by
  rw [h.w] at hx
  obtain ⟨z,_,rfl⟩ := hx
  filter_upwards [burst_late z] with n hn
  obtain ⟨y,rfl⟩ := hn; exact ⟨y,rfl⟩

lemma Reveals.burst_w (h : F.Reveals s p f) (d) (n) (x) :
    f.f (burst R M n x) ∈ (F.w d).space ↔ ∀ i, x i ∈ p (d+s.bill i) := by
  rw [h.mem_w,(h.tight d).burst (h.ramp d)]

lemma Reveals.eta_w (h : F.Reveals s p f) (d) (x) :
    f.f (eta R M x) ∈ (F.w d).space ↔ x ∈ p d := by
  rw [h.mem_w,(h.tight d).eta (h.ramp d),add_zero]

lemma Reveals.eta_W (h : F.Reveals s p f) (d) (x) :
    f.f (eta R M x) ∈ F.W d ↔ x ∈ p d := by
  rw [F.mem_W, h.eta_w]
  have hh := (eta_sections (eta R M x)).mpr ⟨x,rfl⟩
  exact and_iff_left ⟨f.homog hh.1, f.cycle hh.2⟩

lemma Reveals.W (h : F.Reveals s p f) (d) :
    F.W d = (p d).map (f.f.comp (eta R M)) := by
  apply le_antisymm
  · rintro x ⟨hx, hp, hc⟩
    rw [h.w] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨z,rfl⟩ := (eta_sections y).mp ⟨h.inj (by rwa [←f.p_f]),h.inj (by rwa [map_zero,←f.d_f])⟩
    have hz := ((h.tight d).eta (h.ramp d) z).mp hy
    rw [add_zero] at hz
    exact ⟨z,hz,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (h.eta_W d x).mpr hx

lemma Reveals.mono (h : F.Reveals s p f) : Monotone p :=
  fun d e he x hx => (h.eta_w e x).mp (F.mono he ((h.eta_w d x).mpr hx))

lemma Reveals.ramp_ash (h : F.Reveals s p f) (K) (d) :
    s.Ramp (fun u => ash p K (d+u)) := by
  simp only [ash,←sub_add_eq_add_sub]
  exact Score.ramp_iSup fun _ => Score.ramp_iSup fun _ => Score.ramp_iSup fun _ => h.ramp _

lemma Reveals.burst_den (h : F.Reveals s p f) (K) (d) (n) (x) :
    f.f (burst R M n x) ∈ (F.den K d).space ↔
      ∀ i, f.f (eta R M (x i)) ∈ (F.den K (d+s.bill i)).space := by
  simp only [h.mem_den]
  rw [Score.burst_eta (h.ramp_ash K d) h.recurs]
  simp [add_assoc]

lemma Reveals.loupe (h : F.Reveals s p f) : F.Loupe := by
  intro d e K x hx he
  obtain ⟨n,y,rfl⟩ := (h.late hx).exists
  rw [h.burst_w] at hx
  rw [h.burst_den,not_forall] at he
  obtain ⟨i,hi⟩ := he
  exact ⟨_,_,(h.eta_W _ _).mpr (hx i), hi, fun L g hy => (h.burst_den ..).mp hy i⟩

lemma Reveals.pad_den (h : F.Reveals s p f) (m) (s' : Score D) (n)
    (hblock : ∀ k < n, s.l (m+k) = s'.l k ∧ s.r (m+k) = s'.r k)
    (K) (d) (x) :
    f.f (burst R M (m+n) ((pad m R M n).f x)) ∈ (F.den K d).space ↔
      ∀ j, f.f (eta R M (x j)) ∈ (F.den K (d+s'.bill j)).space := by
  rw [h.burst_den]
  have test (i) (j) :
      f.f (eta R M ((pad m R M n).f x (joinAt m n i j))) ∈ (F.den K (d+s.bill (joinAt m n i j))).space ↔
      f.f (eta R M (seed m R M (x j) i)) ∈ (F.den K (d+s'.bill j+s.bill i)).space := by
    rw [bill_join m s s' n hblock, pad_join, add_comm (s.bill _) _, ←add_assoc]
    rfl
  constructor
  · intro a j
    rw [←burst_seed _ _ m,h.burst_den]
    intro i; exact (test i j).mp (a _)
  · intro a k
    obtain ⟨i,j,rfl⟩ : ∃ i j, joinAt m n i j = k := ⟨_,_, join_split ..⟩
    specialize a j
    rw [←burst_seed _ _ m,h.burst_den] at a
    exact (test i j).mpr (a i)

lemma Reveals.pad_w (h : F.Reveals s p f) (m) (s' : Score D) (n)
    (hblock : ∀ k < n, s.l (m+k) = s'.l k ∧ s.r (m+k) = s'.r k)
    (d) (x) :
    f.f (burst R M (m+n) ((pad m R M n).f x)) ∈ (F.w d).space ↔
      ∀ j, x j ∈ p (d+s'.bill j) := by
  simpa only [F.den_singleton (le_refl 0),sub_zero,h.eta_w] using
    h.pad_den m s' n hblock {0} d x

lemma Reveals.pad_inj (h : F.Reveals s p f) (m n) :
    Function.Injective (fun x => f.f (burst R M (m+n) ((pad m R M n).f x))) := by
  obtain ⟨i,hi⟩ : ∃ i : Dot m, i.wt = 0 := by
    induction m with
    | zero => exact ⟨.root,rfl⟩
    | succ m ih => obtain ⟨i,hi⟩ := ih; exact ⟨i.l,by rw [Dot.wt,hi]⟩
  intro x y e; funext j
  have eq := congrFun (burst_inj _ _ _ (h.inj e)) (joinAt m n i j)
  simpa [pad_join,hi] using eq

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
