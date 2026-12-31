module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Blip

/-!
# Naturality of finite echo
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {J : Type} [Fintype J] {r : Radar K J} {D : Cadre K}
    {U V : Coef} {x y p : ℕ} {e : Seam K} {g w v : ℕ →₀ Pole K} {i j : J}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Burst] in
lemma kernel_mem {t : Pole K → Pole K → Prop} {a : D.M U} :
    a ∈ kernel D U x y t v ↔ a ∈ D.X U v ∧ ∀ m n, t m n →
      ∃ b ∈ D.X U (v - Finsupp.single x m), ∃ c ∈ D.X U (v - Finsupp.single y n), b+c=a := by
  change a ∈ D.X U v ⊓ (⨅ m, ⨅ n, ⨅ (_ : t m n), D.X U (v - Finsupp.single x m) ⊔
    D.X U (v - Finsupp.single y n)) ↔ _
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_sup]

section
variable (f : D.M U →+ D.M V) (hf : ∀ {d a}, a ∈ D.X U d → f a ∈ D.X V d)
include hf

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Burst] in
lemma kernel_image {t : Pole K → Pole K → Prop} {a : D.M U}
    (h : a ∈ kernel D U x y t v) :
    f a ∈ kernel D V x y t v := by
  rw [kernel_mem] at h ⊢
  refine ⟨hf h.1, fun m n hmn => ?_⟩
  obtain ⟨b, hb, c, hc, rfl⟩ := h.2 m n hmn
  exact ⟨_, hf hb, _, hf hc, (map_add ..).symm⟩

omit [Fintype J] in
lemma Hit.image {b c}
    (h : Hit r D U x y p e v i j b c) :
    Hit r D V x y p e v i j (f b) (f c) where
  section_ := hf h.section_
  tooth t := by simpa only [map_sub, map_zsmul] using kernel_image f hf (h.tooth t)

lemma Ping.image {a b ε c u z}
    (h : Ping r D U x y p e g w v i a b ε c u z) :
    Ping r D V x y p e g w v i (f a) (fun j => f (b j)) (f ε) (fun j => f (c j)) (f u) (f z) where
  hits j := (h.hits j).image f hf
  whole := hf h.whole
  far := hf h.far
  seam := by simpa only [map_sub, map_nsmul, map_sum] using kernel_image f hf h.seam

lemma Blip.image {a b ε}
    (h : Blip r D U x y p e g w v i a b ε) :
    Blip r D V x y p e g w v i (f a) (fun j => f (b j)) (f ε) := by
  obtain ⟨_, _, _, h⟩ := h
  exact ⟨_, _, _, h.image f hf⟩

end

lemma Blip.map {a b ε} (h : Blip r D U x y p e g w v i a b ε) (f : U →+ V) :
    Blip r D V x y p e g w v i (D.map f a) (fun j => D.map f (b j)) (D.map f ε) :=
  h.image (D.map f).toAddMonoidHom (fun {d _} hx => D.goes f d hx)

lemma Ping.act {a b ε c u z} (h : Ping r D U x y p e g w v i a b ε c u z) (t : D.E.M) :
    Ping r D U x y p e g w v i (t • a) (t • b) (t • ε) (t • c) (t • u) (t • z) :=
  h.image (DistribSMul.toAddMonoidHom _ t)
    (fun {d _} => (D.X U d).smul_mem (D.E.of t))

lemma Blip.act {a b ε} (h : Blip r D U x y p e g w v i a b ε) (t : D.E.M) :
    Blip r D U x y p e g w v i (t • a) (t • b) (t • ε) := by
  obtain ⟨_, _, _, h⟩ := h
  exact ⟨_, _, _, h.act t⟩

lemma Blip.zero : Blip r D U x y p e g w v i 0 0 0 := by
  refine ⟨0, 0, 0, fun j => ⟨(D.X _ _).zero_mem, fun _ => ?_⟩, (D.X _ _).zero_mem,
    (D.X _ _).zero_mem, ?_⟩ <;> simp

omit [Fintype J] in
lemma Hit.act {b c} (h : Hit r D U x y p e v i j b c) (t : D.E.M) :
    Hit r D U x y p e v i j (t • b) (t • c) :=
  h.image (DistribSMul.toAddMonoidHom _ t)
    (fun {d _} => (D.X U d).smul_mem (D.E.of t))

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
