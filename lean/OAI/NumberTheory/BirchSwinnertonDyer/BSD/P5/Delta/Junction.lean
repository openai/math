module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Multiple
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting.Seating
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.PairAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Hunt
import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic

/-!
# Descending the local comparison

Make the calculation on faces in a larger category, then come back:
the format of the answer on the paired side lets us descend
along a fully faithful exact embedding.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory Limits P3.Paired

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
    (K : D ⥤ E) [K.Full] [K.Faithful]
    [PreservesFiniteLimits K] [PreservesFiniteColimits K]

section
variable {X : D} {d : X ⟶ X} {O : ℤ → D}

def Answer.desc (j : Answer (K.map d) (across K O)) : Answer d O where
  vanish i ne := by
    rw [IsZero.iff_id_eq_zero]
    apply K.map_injective
    exact (j.vanish i ne).eq_of_src _ _
  q := K.preimage j.q
  ses := (isSES_map_iff K).mp (by simpa using j.ses)

lemma Answer.Compatible.desc {j : Answer (K.map d) (across K O)} {f} {a : Acts O}
    (h : j.Compatible (K.map f) (over K a)) :
    (j.desc K).Compatible f a := by
  apply K.map_injective
  simpa only [Answer.desc, K.map_comp, K.map_preimage] using! h

end

variable {B : Type*} [Category* B] [Preadditive B]
    {F : B ⥤ D} [F.Additive] [K.Additive]
    {P : Pair B ℤ} {X : B} {d : X ⟶ X}
    {J : Type*} {u : J → (P ⟶ P)} {v : J → (X ⟶ X)}

lemma CentralAnswer.desc (h : CentralAnswer (F ⋙ K) d u v) :
    CentralAnswer F d u v := by
  intro m
  obtain ⟨j, h₁, h₂⟩ := h (inferInstanceAs (Mono (K.map (F.map d))))
  let t := (acrossCurve K (P.map F)).symm
  refine ⟨(j.transport t).desc K, fun z => ?_, fun i z => ?_⟩
  · refine Answer.Compatible.desc K ((h₁ z).transport ?_)
    exact (acrossCurve_comm K (Pair.mapHom F (centerPair z P))).symm
  · refine Answer.Compatible.desc K ((h₂ i z).transport ?_)
    exact (acrossCurve_comm K (Pair.mapHom F (u i ≫ centerPair z P))).symm

end
end BSD.P5.Delta

/-!
# Rebase on a singleton

Singleton-laned realization at depth zero is ungraded realization,
canonically. Abstract rebase calculation to convert central answers
with singleton pin to pin replies.
-/

@[expose] public section

namespace BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory Limits P3.Vol Depth

section

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [CostLinear ℝ C] [HasTower C] [TowerCost C]

abbrev unitEnt (X : C) : EntCat C := (DSeq.single 0 X).ent

def unitStage (X : C) : Entire.of X ≅ stage (unitEnt X) where
  hom := Entire.const (Tame.of_ocost_zero ((DSeq.single 0 X).ocost_tι ()))
  inv := Entire.const (Tame.of_ocost_zero ((DSeq.single 0 X).ocost_tπ ()))
  hom_inv_id := by
    apply Entire.ext
    exact (unitEnt X).seq.tι_tπ ()
  inv_hom_id := by
    apply Entire.ext
    change (unitEnt X).seq.tπ () ≫ (unitEnt X).seq.tι () = 𝟙 _
    refine DSeq.tower_ext _ ?_
    rintro ⟨⟩
    rw [Category.assoc,DSeq.tι_tπ,Category.id_comp,Category.comp_id]

variable {X Y : C}

omit [CostLinear ℝ C] in
lemma unit_stage (f : unitEnt X ⟶ unitEnt Y) (g : Entire.of X ⟶ Entire.of Y)
    (e : f () () = g.series) {r t a} (h : Depth.Acts f r t a) :
    (unitStage X).hom ≫ a = g ≫ (unitStage Y).hom := by
  rw [← cancel_mono (unitStage Y).inv,Category.assoc,Category.assoc,
    Iso.hom_inv_id,Category.comp_id]
  apply Entire.ext
  rw [← e]
  have h' := h.emits.get () ()
  simpa [DSeq.rIn,DSeq.rProj,Shape.level] using! h'

variable {D : Type*} [Category* D] [HasColimitsOfShape Speed D]
    (F : Entire C ⥤ D)

def unitIso (X : C) : F.obj (Entire.of X) ≅ (growth F).obj (unitEnt X) :=
  have := isIso_growthι_of_zero F (X:=unitEnt X) (fun _ => rfl) ⟨1,one_pos⟩
  F.mapIso (unitStage X) ≪≫ asIso (growthι F (unitEnt X) ⟨1,one_pos⟩)

lemma unit_naturality (f : unitEnt X ⟶ unitEnt Y) (g : Entire.of X ⟶ Entire.of Y)
    (e : f () () = g.series) :
    (unitIso F X).hom ≫ (growth F).map f = F.map g ≫ (unitIso F Y).hom := by
  obtain ⟨t,a,h⟩ := f.exists_acts ⟨1,one_pos⟩
  unfold unitIso
  rw [Iso.trans_hom,Iso.trans_hom,Category.assoc,asIso_hom,asIso_hom,h.naturality F]
  rw [Functor.mapIso_hom,Functor.mapIso_hom, ← F.map_comp_assoc, unit_stage f g e h,
    F.map_comp,Category.assoc,
    growthι_eq_of_zero F (X:=unitEnt Y) (fun _ => rfl) t ⟨1,one_pos⟩]

end

section
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]

def complexScalar (z : ℂ) : CatCenter C where
  app X := z • 𝟙 X
  naturality _ _ f := by
    change f ≫ (z • 𝟙 _) = (z • 𝟙 _) ≫ f
    rw [Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id]

lemma comp_scalar {X Y : C} (f : X ⟶ Y) (z : ℂ) :
    f ≫ (complexScalar z).app _ = z • f :=
  (Linear.comp_smul _ _ _ f z (𝟙 _)).trans (by rw [Category.comp_id])

open P3.Paired in
lemma pair_scalar {A B : Pair C ℤ} (f : A ⟶ B) (z : ℂ) :
    f ≫ centerPair (complexScalar z) _ = z • f :=
  Pair.hom_ext (fun _ => comp_scalar _ z)
end

section
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

def variableScalar : CatCenter (EntCat C) where
  app := EntCat.variableMap
  naturality _ _ f := EntCat.variableMap_naturality f

lemma variable_unit (X : C) :
    (variableScalar.app (unitEnt X)) () () =
      (Entire.variableMap (Entire.of X)).series := by
  change Formal.monomial 1 (Mat.id (unitEnt X).seq.base () ()) = _
  rw [Mat.id_self]
  rfl
end

open P3 Joint Paired Germ

variable {P : BSD.Probe} [P.Saturated] {J : Type*}
    (m : Pin P J) (p : Nat.Primes)
    {A : Pairs P} (u : J → (A ⟶ A))
    (d : unitEnt m.B ⟶ unitEnt m.B) (v : J → (unitEnt m.B ⟶ unitEnt m.B))

abbrev grow (i) (D) := growth (O i D (S:=P))

theorem reply_of
    (one : d () () = (𝟙 _ - m.M p).series)
    (ops : ∀ a, (v a) () () = (m.k a).series)
    (base : ∀ i D, CentralAnswer (grow i D) d u v) :
    m.Reply p u := by
  intro i D
  let j := unitIso (O i D) m.B
  have e : m.d p i D ≫ j.hom = j.hom ≫ (grow i D).map d :=
    (unit_naturality _ _ _ one).symm
  have mono : Mono ((grow i D).map d) := by
    have := m.mono_d p i D
    rw [← j.inv_hom_id_assoc ((grow i D).map d), ← e]
    infer_instance
  obtain ⟨r,h,k⟩ := base i D mono
  refine ⟨r.rebase j.hom e, fun z a => ?_, ?_⟩
  · have c := k a (complexScalar z)
    rw [comp_scalar,pair_scalar] at c
    exact c.rebase e (unit_naturality _ _ _ (congrArg (z • ·) (ops a))).symm
  · exact (h variableScalar).rebase e (unit_naturality _ _ _ (variable_unit m.B)).symm

end
end BSD.P5.Delta

end

/-!
# Junction

The arithmetic and analytic constructions on the **same** deck
(`Setting.seating`) yield an actual calibrated reference pin with
the cohomological comparison.
-/

namespace BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory Limits P4 Invariant P3.Vol Depth FlagBan Joint

attribute [local irreducible] FlagBan.instPreadditive

section
variable {B : Basin} {X Y : PropCat (FlagBan ℝ B.R.sat)}

abbrev upward (B : Basin) := complexify B.R.sat ⋙ Q ℂ B.R.sat

lemma into_stamp (f : X ⟶ Y) (l : ℝ) (i : Y.seq.ι) (j : X.seq.ι) :
    ((sky B).map ((PMCat.static _).map f ≫ stamp _ l)) i j =
      Formal.atom l ((upward B).map (f i j)) := by
  have e (n : ℕ) :
      PMCat.series ((PMCat.static _).map f ≫ stamp _ l) n =
        ((-l)^n / n.factorial) • f := by
    rw [PMCat.series_comp, PMCat.series_static,series_stamp]
    simp [Formal.time_apply]
  funext n
  change (upward B).map ((PMCat.series ((PMCat.static _).map f ≫ stamp _ l) n).mat i j) = _
  rw [e,Formal.atom_apply]
  exact (upward B).map_smul (((-l)^n / n.factorial) : ℝ) (f i j)

lemma into_static (f : X ⟶ Y) (i : Y.seq.ι) (j : X.seq.ι) :
    ((sky B).map ((PMCat.static _).map f)) i j =
      Formal.const ((upward B).map (f i j)) := by
  simpa only [stamp_zero, Category.comp_id,Formal.atom_zero_time] using into_stamp f 0 i j

end

variable {s : Setting}

namespace Trial

variable {E : Type*} [Category* E] [Preadditive E] {H : s.SA ⥤ E}
  (t : Trial s.seating H)

/-- Actual calibrated pin on any trial with this seating. -/
public abbrev slot : Slot s where
  X := t.handle.ledger.pin
  phi := t.test.frob
  op a := (t.handle.op a).pin
  compass := t.compass

variable (d : Datum s.B)

abbrev pin := t.slot.pin d
abbrev block := unitEnt (t.pin d).B

abbrev factor : t.block d ⟶ t.block d :=
  localFactor (s.G d) (onward s.B) t.test.frob s.k.l

abbrev opEnt (a : s.J) : t.block d ⟶ t.block d :=
  (transit (s.G d) (onward s.B)).map (t.handle.op a).pin

lemma factor_entry :
    (t.factor d) () () = (𝟙 _ - (t.pin d).M s.p).series := by
  change Sub.sub (Mat.id (t.block d).seq () ()) (((sky s.B).map ((PMCat.static _).map
    ((s.G d).map t.test.frob) ≫ stamp _ s.k.l)) () ()) = _
  rw [into_stamp, Mat.id_self]
  rfl

lemma op_entry (a : s.J) :
    (t.opEnt d a) () () = ((t.pin d).k a).series :=
  into_static ((s.G d).map (t.handle.op a).pin) () ()

public theorem sounds [H.Additive] [H.Faithful] : t.slot.Sounds := by
  intro d
  rw [localPair,localPairAdd_eq]
  refine reply_of _ _ _ (t.factor d) (t.opEnt d) (t.factor_entry d) (t.op_entry d) ?_
  intro i D
  apply CentralAnswer.desc SharedCat.Pro.const
  exact answer_multiple t.test (s.tempo d t.handle) (s.station d t.handle)
    (onward s.B) (tailRaw d s.S s.hs s.hp s.aboard) (grow i D ⋙ SharedCat.Pro.const) t.acts
    (s.station_compatible d t.handle)

open P3 P3.Germ

/-- Thus both sides of the presentation intertwine: for the
quotient map use `sounds`, for the first arrow here is the
commutation with coefficients (and the variable is central by
`Entire.variableMap_naturality`). -/
public theorem slot_left (i : Precision.Index) (D : Disk) (z : ℂ) (a : s.J) :
    let m := t.slot.pin d
    (O i D).map (z • m.k a) ≫ m.d s.p i D =
      m.d s.p i D ≫ (O i D).map (z • m.k a) := by
  intro m
  have e : t.slot.op a ≫ t.slot.phi = t.slot.phi ≫ t.slot.op a := t.test.commute (t.acts a)
  have h : m.op a ≫ m.phi = m.phi ≫ m.op a :=
    (turnY d).map_comp .. |>.symm.trans (by rw [e]; exact (turnY d).map_comp ..)
  have j : m.k a ≫ m.M s.p = m.M s.p ≫ m.k a := by
    apply Entire.ext
    change (m.k a).series ≫ (m.M s.p).series = (m.M s.p).series ≫ (m.k a).series
    rw [Pin.k_series, Pin.M_series]
    funext n
    rw [Formal.const_comp_apply,Formal.comp_const_apply,Formal.atom_apply,
      Linear.comp_smul,Linear.smul_comp,h]
  rw [Pin.d, ← Functor.map_comp, ← Functor.map_comp,
    Linear.smul_comp,Linear.comp_smul, Preadditive.sub_comp,Preadditive.comp_sub,
    Category.comp_id,Category.id_comp,j]

end Trial

public theorem junction (s : Setting) : ∃ u : Slot s, u.Sounds ∧ u.Moves :=
  let ⟨_,_,_,_,_,_,⟨t⟩⟩ := s.seating_tested
  ⟨t.slot,t.sounds,t.moved⟩

end
end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
