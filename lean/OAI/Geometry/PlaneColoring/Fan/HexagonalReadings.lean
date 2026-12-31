module
public import OAI.Geometry.PlaneColoring.CircleWords
public import OAI.Geometry.PlaneColoring.Fan.Phase

/-!
# Words and Fan

Bridge between clusters of simultaneous readings, single-palette clusters,
and globally synchronized readings.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology Words

variable {H : Cover}

lemma shift_plus (θ k t ε) : shift (θ + k) t ε = shift θ t ε + k := by
  rw [shift, shift, add_right_comm]

lemma map_shift_germ (θ t) : map (shift θ t) (𝓝[>] 0) = germ θ t := by
  rw [← germ_true]
  unfold shift
  cases t
  · simpa [Function.comp_def, shift, add_comm] using calc
      map ((· + θ) ∘ Neg.neg) (germ 0 true) =
          map (· + θ) (germ (-0) false) := by rw [← map_map, map_neg_germ]; rfl
      _ = _ := map_add_germ _ _ _
  · simpa [shift, add_comm] using map_add_germ 0 θ true

def Phase.word (p : Phase H) (t : Bool) (x : ℂ) : Word := fun k => p.read t x k.val

lemma Phase.read_eq_word (p : Phase H) (t x) (m : ℤ) :
    p.read t x m = p.word t x m := by
  refine p.read_congr _ _ ?_
  simpa using (ray_hex p.α m).symm

lemma Frame.sample_eq_word {l} (f : Frame H l) (x d t) :
    f.sample x d t = (f.phase d.j).word t x d.k.toNat := by
  simpa [sample] using (f.phase d.j).read_eq_word t x d.k.toNat

lemma Phase.eventually_plot (p : Phase H) (t x) :
    ∀ᶠ ε in (p.ultra t : Filter ℝ), H.plot x (shift p.α t ε) (p.word t x) := by
  simp_rw [Cover.plot_iff]
  apply eventually_all.mpr
  intro k
  simpa [word, shift_plus] using p.reading t x k.val

lemma Phase.word_mem (p : Phase H) (t x) : p.word t x ∈ (H.plot x).cl p.α t := by
  rw [Plot.mem_cl_iff, ← map_shift_germ, frequently_map]
  exact (p.eventually_plot t x).frequently.filter_mono (p.generic t).1

lemma Phase.exists_word {θ : ℝ} {x : ℂ} {u v : Word}
    (hu : u ∈ (H.plot x).cl θ false) (hv : v ∈ (H.plot x).cl θ true) :
    ∃ p : Phase H, p.α = θ ∧ p.word false x = u ∧ p.word true x = v := by
  let w (t : Bool) := if t then v else u
  have hw (t) : ∃ᶠ ε in 𝓝[>] 0, H.plot x (shift θ t ε) (w t) := by
    rw [← frequently_map (P := fun z => H.plot x z (w t)), map_shift_germ]
    cases t
    · exact hu
    · exact hv
  obtain ⟨p, hp, h⟩ := Phase.exists_extend (H := H) (α := θ) (fun t _ k => w t k)
    (fun _ => {z | z.1 = x}) (by
      intro t s _ hs
      exact (hw t).mono fun _ he z hz => by
        rw [shift_plus, show z.1 = x from hs hz]
        exact H.plot_int x he z.2)
  have hh (t) : p.word t x = w t := by
    funext k
    simpa [word] using h t x k.val rfl
  exact ⟨p, hp, hh false, hh true⟩

variable {θ : ℝ} {x : ℂ} {t : Bool} {a : Palette}

lemma Phase.exists_letter (k : ℤ) (ha : Cluster H x (θ + k) t a) :
    ∃ p : Phase H, p.α = θ ∧ p.word t x k = a := by
  obtain ⟨p, hp, h⟩ := Phase.exists_extend (H := H) (α := θ) (fun _ _ _ => a)
    (fun u => {z | u = t ∧ z = (x,k)}) (by
      intro u s _ hs
      exact ha.mono fun _ he z hz => by
        obtain ⟨rfl, rfl⟩ := hs hz
        exact he)
  exact ⟨p, hp, by rw [← read_eq_word]; exact h t x k ⟨rfl,rfl⟩⟩

lemma cluster_iff_int (k : ℤ) :
    Cluster H x (θ + k) t a ↔ ∃ w ∈ (H.plot x).cl θ t, w k = a := by
  constructor
  · intro h
    obtain ⟨p, rfl, hp⟩ := Phase.exists_letter k h
    exact ⟨_, p.word_mem _ _, hp⟩
  · rintro ⟨w, hw, rfl⟩
    rw [Plot.mem_cl_iff, ← map_shift_germ, frequently_map] at hw
    exact hw.mono fun _ he => by rw [shift_plus]; exact H.plot_int x he k

lemma cluster_iff (k : Hex) :
    Cluster H x (θ + k.val) t a ↔ ∃ w ∈ (H.plot x).cl θ t, w k = a := by
  simpa using cluster_iff_int (θ := θ) (H := H) (x := x) (t := t) (a := a) k.val

lemma cluster_iff_nat (k : ℕ) :
    Cluster H x (θ + k) t a ↔ ∃ w ∈ (H.plot x).cl θ t, w k = a := by
  simpa using cluster_iff_int (θ := θ) (H := H) (x := x) (t := t) (a := a) k

end OAI.Geometry.PlaneColoring.Fan
