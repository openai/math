module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Time
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesLevel


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

abbrev TimeAxis := TimeType GQ

namespace Level

variable (F : Level)

abbrev degree := Module.finrank ℚ F

lemma degree_pos : 0 < F.degree := Module.finrank_pos

lemma card_G : Nat.card F.G = F.degree := IsGalois.card_aut_eq_finrank ℚ F

abbrev Time := TimeType F.G

def resTime : TimeAxis →* F.Time := TimeType.map F.res

@[simp] lemma resTime_t (z) : (F.resTime z).t = z.t := rfl
@[simp] lemma resTime_g (z) : (F.resTime z).g = F.res z.g := rfl
@[simp] lemma resTime_mk (t g) : F.resTime ⟨t,g⟩ = ⟨t,F.res g⟩ := rfl

@[fun_prop] lemma continuous_resTime : Continuous F.resTime :=
  TimeType.continuous_map F.continuous_res

lemma surjective_resTime : Function.Surjective F.resTime := by
  rintro ⟨t,g⟩
  obtain ⟨g,rfl⟩ := F.surjective_res g
  exact ⟨⟨t,g⟩, rfl⟩

variable {F} {L M : Level}

def restrTime (h : F ≤ L) : L.Time →* F.Time := TimeType.map (restr h)


@[simp] lemma restrTime_t (h : F ≤ L) (z) : (restrTime h z).t = z.t := rfl
@[simp] lemma restrTime_g (h : F ≤ L) (z) : (restrTime h z).g = restr h z.g := rfl
@[simp] lemma restrTime_mk (h : F ≤ L) (t g) : restrTime h ⟨t,g⟩ = ⟨t,restr h g⟩ := rfl

@[simp] lemma restrTime_resTime (h : F ≤ L) (z) :
    restrTime h (L.resTime z) = F.resTime z := TimeType.ext rfl (restr_res h _)

@[simp] lemma restrTime_rfl (h : F ≤ F) (z) : restrTime h z = z :=
  TimeType.ext rfl (restr_rfl h _)

@[simp] lemma restrTime_trans (h : F ≤ L) (k : L ≤ M) (z) :
    restrTime h (restrTime k z) = restrTime (h.trans k) z :=
  TimeType.ext rfl (restr_trans h k _)

lemma surjective_restrTime (h : F ≤ L) : Function.Surjective (restrTime h) := by
  rintro z
  obtain ⟨x,rfl⟩ := F.surjective_resTime z
  exact ⟨_, restrTime_resTime h x⟩

@[fun_prop] lemma continuous_restrTime (h : F ≤ L) : Continuous (restrTime h) :=
  TimeType.continuous_map continuous_of_discreteTopology

end Level


/-- Time cell, recording a particular level. -/
structure TimeCell where
  F : Level
  g : F.G
  a : ℝ
  b : ℝ
  lt : a < b

namespace TimeCell

variable (c : TimeCell)

def dur := c.b - c.a
def mass := c.dur / (c.F.degree : ℝ)
def mid := (c.a + c.b) / 2
def center : TimeAxis := ⟨c.mid,(c.F.surjective_res c.g).choose⟩

def set : Set TimeAxis := {z | z.t ∈ Set.Ico c.a c.b ∧ c.F.res z.g = c.g}
def localSet : Set c.F.Time := {z | z.t ∈ Set.Ico c.a c.b ∧ z.g = c.g}

def Refines (d : TimeCell) : Prop := d.F ≤ c.F ∧ c.set ⊆ d.set

/-- Right translate. -/
def translate (u : TimeAxis) : TimeCell :=
  ⟨c.F, c.g * c.F.res u.g, c.a + u.t, c.b + u.t, by gcongr; exact c.lt⟩

lemma dur_pos : 0 < c.dur := sub_pos.mpr c.lt

lemma mass_pos : 0 < c.mass := div_pos c.dur_pos (by exact_mod_cast c.F.degree_pos)

@[simp] lemma center_t : c.center.t = c.mid := rfl
@[simp] lemma res_center_g : c.F.res c.center.g = c.g := (c.F.surjective_res _).choose_spec

lemma mem_set (z) : z ∈ c.set ↔ z.t ∈ Set.Ico c.a c.b ∧ c.F.res z.g = c.g := Iff.rfl

end TimeCell

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
