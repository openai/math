module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Parade.MarchFlock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Drum
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Assembly.Fit.Assemble

/-!
# Palette parade drums
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I M : Type} {J : M → Type} {U : UFrame I} {X : UFrame M}
    {V : ∀ k, UFrame (J k)} {f : (X.bind V).Reindex U}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d : District g W I} {e : ∀ k, District g W (J k)}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open Travel

variable {r : ParadeRhythm X V U} {n : ℕ} {x y : Palette g.clock U} {i j : H.Pad U}

namespace Parade

variable (p : H.Parade D q d e r.f)

omit [Serre.Available] in
lemma matchesPal (hx : d.Pal n x)
    (hy : ∀ᶠ k in X.f, (e k).Pal n (r.pal x k)) :
    (H.march d e n r.f).Match x (r.pal x) where
  left := hx
  right := hy
  shape _ := rfl
  weld := show read _ _ _ from .of_forall (fun _ _ _ => rfl)

include p

lemma spans (hr : r.Steady) (hx : d.Pal n x) (time : i.tempo = r.t)
    (rows : ∀ᶠ k in X.f, H.Here (e k) n (r.beat k) (r.pal x k) (r.pad H i k)) :
    (H.march d e n r.f).Span (H.platform x i)
      (fun k => H.platform (r.pal x k) (r.pad H i k)) where
  time := show i.tempo.Valid from time.symm ▸ hr.valid
  right := rows.mono fun _ a => a.platform_apt
  pal := matchesPal hx (rows.mono fun _ a => a.pal)
  card := hr.sync.mono fun k s =>
    ⟨show i.tempo.Sync (r.row k) (r.beat k) from time.symm ▸ s, rfl, rfl⟩
  merge := (Theme.gather_iff p.bij ..).mpr fun _ => rfl

lemma span (hi : H.Drum d e n r x i) :
    (H.march d e n r.f).Span (H.platform x i)
      (fun k => H.platform (r.pal x k) (r.pad H i k)) :=
  p.spans hi.steady hi.pal hi.time hi.rows


variable [Theme.GrowLaw]

lemma drum (hr : r.Steady) (hx : d.Pal n x) (time : i.tempo = r.t)
    (rows : ∀ᶠ k in X.f, H.Here (e k) n (r.beat k) (r.pal x k) (r.pad H i k)) :
    H.Drum d e n r x i := by
  refine ⟨⟨?_, time⟩, rows, hr⟩
  obtain ⟨k, hk⟩ := rows.exists
  have h : H.flat (H.platform x i) = i := by
    have e' : i.pal = x.shape := hk.face_eq
    exact congrArg (fun z => {i with pal := z}) e'.symm
  rw [← h]
  exact flat_at ((p.flock n).fit.apt (p.spans hr hx time rows))

lemma drum_exists (hr : r.Steady) (hx : d.Pal n x)
    (hy : ∀ᶠ k in X.f, (e k).Pal n (r.pal x k)) :
    ∃ i, H.Drum d e n r x i := by
  have fit := (p.flock n).fit
  obtain ⟨m, m', hm⟩ := fit.has_span (matchesPal hx hy) hr.valid (hr.good.and hr.sync) 0
  refine ⟨⟨x.shape, r.t, 0, m⟩, p.drum hr hx rfl ?_⟩
  have eq := (Theme.gather_iff p.bij m' m).mp hm.merge
  refine hm.right.mono fun k hk => ⟨?_, rfl⟩
  rw [← eq k] at hk
  exact flat_at hk

end Parade
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
