module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag.Spectral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Desk.Song

/-!
# Comparison from transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag

open Common Hodge MatRep Module

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}

lemma transport_exists (A : X.Desk) (cr : X.IsCris) (hi : A.i = 1) :
    ∃ T : Transport p ι, Graph T X A.B := by
  have ex {Y : Tube p} (flat : Y.Flat) (x y : Mark Y) :
      ∃! M, A.Song x.r y.r M := by
    let u : Band p Y.R := ⟨x.r, y.r, 1, fun _ => mark_assoc x y,
      mark_pair x flat, inferInstance, mark_complete x⟩
    have cov : u.Covered Set.univ := by
      intro J hj hp hz
      obtain ⟨g, hg⟩ := covered flat x y J hj hp hz
      refine ⟨g, trivial, fun a => ?_⟩
      obtain ⟨s, n, h⟩ := hg a
      exact ⟨s, n, Filter.Eventually.of_forall fun _ => h _⟩
    obtain ⟨M, h⟩ := A.exists_song cr u rfl hi cov
    exact ⟨M, h, fun _ h' => A.song_unique cr u rfl hi h' h⟩
  obtain ⟨T, hT⟩ := transport (fun x y => A.Song x.r y.r)
    (fun _ => A.song_refl _)
    (fun _ _ _ _ _ h k => h.trans k)
    (fun g _ _ _ h => h.map g.r)
    ex
  refine ⟨T, fun g => ?_⟩
  rw [MatRep.galFrame, MIso.val_mul, ← A.graph_song cr g (hT (Hom.id _) (spin g)),
    MIso.inv_val_mul]

theorem integral {B : MIso ι ι (Mer p)} {m : ℕ}
    (hw : X.DRWeights 0 m) (hx : X.IsCris)
    (hB : X.IsFrame 1 B) :
    ∃ (b : Basis ι ℚ_[p] (DR (base p) X.V)) (w : ι → ℤ) (A : MIso ι ι (AInf p)),
      DR.Adapted (K := base p) b w ∧
      A.val.map (legCp p 0) = (X.jets 0 B b).map (θCp p) ∧
      ∀ n : ℕ, n ≤ (p : ℕ) →
        A.val.map ((algebraMap _ (Jet p n)).comp (legPlus p 0)) =
          (X.jets 0 B b).map (algebraMap _ (Jet p n)) := by
  let D : X.Desk := ⟨1, B, hB, m, hw⟩
  obtain ⟨_, hg⟩ := transport_exists D hx rfl
  obtain ⟨c, b, w, ad, e⟩ := choose_crystal hg hB
  obtain ⟨A, h⟩ := c.integral
  exact ⟨b, w, A, ad, e ▸ h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag
