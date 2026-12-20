module
public import OAI.NumberTheory.HeckeWeil.G.UWeb
public import OAI.NumberTheory.HeckeWeil.G.Embed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Ultralimits of recodings and web embeddings -/

namespace Ultra

open Filter

variable {ι : Type 1} {U : Ultrafilter ι} {F G : ι → Frame}
variable (r : ∀ i, Recode (F i) (G i)) {A B : frame U F}

namespace Aux

abbrev reg (A : frame U F) : frame U G := fun i => r i (A i)

def sendGate : (A ⟶ᵍ B) → (reg r A ⟶ᵍ reg r B) :=
  UP.map (fun i => (r i).map)

lemma send_gate (p : Patch U) (g : Sections p A B) :
    sendGate r (gate p g) = gate p (fun i hi => (r i).map (g i hi)) := rfl

lemma send_total (g : ∀ i, A i ⟶ᵍ B i) :
    sendGate r (total U g) = total U (fun i => (r i).map (g i)) := rfl

end Aux

open Aux

/-- Ultralimit of a recoding. -/
@[implicit_reducible] def recode (U : Ultrafilter ι) (r : ∀ i, Recode (F i) (G i)) :
    Recode (frame U F) (frame U G) where
  obj := reg r
  map := sendGate r
  zip A B := total U fun i => (r i).zip (A i) (B i)
  start := total U fun i => (r i).start
  map_id A := by
    rw [id_total, id_total, send_total]
    exact total_eq.mpr (Eventually.of_forall fun i => (r i).map_id _)
  map_seq g k := by
    induction g, k using gate_cases₂
    rw [seq_gate, send_gate, send_gate, send_gate, seq_gate]
    exact gate_eq.mpr (Eventually.of_forall fun i _ _ => (r i).map_seq ..)
  zip_par g k := by
    induction g, k using gate_cases₂
    rename_i p g k
    simp only [par_gate, send_gate, total_gate p, seq_gate]
    exact gate_eq.mpr (Eventually.of_forall fun i _ _ => (r i).zip_par ..)
  zip_swap A B := by
    simp only [swap_total, send_total, seq_total]
    exact total_eq.mpr (Eventually.of_forall fun i => (r i).zip_swap ..)
  zip_assoc A B C := by
    simp only [assoc_total, send_total, id_total, par_total, seq_total]
    exact total_eq.mpr (Eventually.of_forall fun i => (r i).zip_assoc ..)
  zip_unitor A := by
    simp only [unitor_total, send_total, id_total, par_total, seq_total]
    exact total_eq.mpr (Eventually.of_forall fun i => (r i).zip_unitor ..)

lemma recode_gate (p : Patch U) (g : Sections p A B) :
    (recode U r).map (gate p g) = gate p (fun i hi => (r i).map (g i hi)) := rfl

lemma recode_total (g : ∀ i, A i ⟶ᵍ B i) :
    (recode U r).map (total U g) = total U (fun i => (r i).map (g i)) := rfl

lemma recode_zip (A B : frame U F) :
    (recode U r).zip A B = total U (fun i => (r i).zip (A i) (B i)) := rfl

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL

variable {W V : ∀ i, Web (F i)} {Y : ∀ i, Web (G i)}

lemma Aux.lemb (j : ∀ i, Emb (W i) (V i))
    {x : ∀ i, W i (A i)} {a : web U W A} (hx : Lim x a) :
    Lim (fun i => j i (x i)) (UL.map 0 (fun i => (j i).map) a) :=
  hx.map_one _ ⟨0, Eventually.of_forall fun i => (dist_eq_zero.mpr ((j i).zero _)).le⟩
    (Eventually.of_forall fun i _ _ => ((j i).dist ..).le)

def emb (U : Ultrafilter ι) (j : ∀ i, Emb (W i) (V i)) :
    Emb (web U W) (web U V) where
  map := UL.map 0 (fun i => (j i).map)
  zero _ := (lemb j lim_zero).eq lim_zero fun i => (j i).zero _
  dist a b := unique_real ((lemb j a.lim_rep).dist (lemb j b.lim_rep))
    (a.lim_rep.dist b.lim_rep) fun i => (j i).dist ..
  ten a b := (lemb j (a.lim_rep.gten b.lim_rep)).eq
    ((lemb j a.lim_rep).gten (lemb j b.lim_rep)) fun i => (j i).ten ..
  act g a := by
    cases g using gate_cases
    rename_i p g
    refine (lemb j (a.lim_rep.gmove p g)).eq_of_ae ((lemb j a.lim_rep).gmove p g) ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi, move_on _ hi, (j i).act]

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.CAT.UL.Lim.gemb (j : ∀ i, Emb (W i) (V i))
    {x : ∀ i, W i (A i)} {a : web U W A} (hx : Lim x a) :
    Lim (fun i => j i (x i)) (emb U j a) :=
  lemb j hx

lemma law_emb [∀ i, Lat (W i)] [∀ i, Lat (V i)] [Free U]
    {j : ∀ i, Emb (W i) (V i)} (h : ∀ i, (j i).Law) :
    (emb U j).Law where
  inf a b := ((a.lim_rep.inf b.lim_rep).gemb j).eq
    ((a.lim_rep.gemb j).inf (b.lim_rep.gemb j)) fun i => (h i).inf ..
  sup a b := ((a.lim_rep.sup b.lim_rep).gemb j).eq
    ((a.lim_rep.gemb j).sup (b.lim_rep.gemb j)) fun i => (h i).sup ..
  shift a s := ((a.lim_rep.shiftConst s).gemb j).eq
    ((a.lim_rep.gemb j).shiftConst s) fun i => (h i).shift ..

abbrev Aux.forget {Y : ∀ i, Web (G i)} (a : web U (fun i => (Y i).pull (r i)) A) :
    web U Y (recode U r A) := a

abbrev out (U : Ultrafilter ι) (Y : ∀ i, Web (G i)) (r : ∀ i, Recode (F i) (G i)) :
    Emb (web U (fun i => (Y i).pull (r i))) ((web U Y).pull (recode U r)) where
  map := forget r
  zero _ := rfl
  dist _ _ := rfl
  ten {A B} a b := by
    change forget r (a ⊗ᵍ b) = (recode U r).zip A B ▷ᵍ (forget r a ⊗ᵍ forget r b)
    rw [recode_zip]
    have h := ((forget r a).lim_rep.gten (forget r b).lim_rep).gact
      (fun i => (r i).zip (A i) (B i))
    exact (a.lim_rep.gten b.lim_rep).unique h
  act g a := by
    change forget r (g ▷ᵍ a) = (recode U r).map g ▷ᵍ forget r a
    cases g using gate_cases
    rename_i p g
    rw [recode_gate]
    have h := (forget r a).lim_rep.gmove p (fun i hi => (r i).map (g i hi))
    refine (a.lim_rep.gmove p g).eq_of_ae h ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi]
    erw [move_on _ hi]
    rfl

abbrev embRecode (U : Ultrafilter ι) (r : ∀ i, Recode (F i) (G i))
    (j : ∀ i, Emb (W i) ((Y i).pull (r i))) :
    Emb (web U W) ((web U Y).pull (recode U r)) :=
  (emb U j).trans (out U Y r)

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.CAT.UL.Lim.grun
    (j : ∀ i, Emb (W i) ((Y i).pull (r i))) {x : ∀ i, W i (A i)} {a : web U W A}
    (hx : Lim x a) :
    Lim (fun i => (j i).run (x i)) ((embRecode U r j).run a) :=
  hx.gemb j

section
variable {E : Frame} {X : Web E} (r : ∀ i, Recode E (G i))
variable (j : ∀ i, Emb X ((Y i).pull (r i)))

lemma Aux.bound_in {C : E} (x : X C) :
    Near U (fun i => (j i).run x) 0 :=
  ⟨_, Eventually.of_forall fun i => ((j i).size_run x).le⟩

abbrev embInto (U : Ultrafilter ι) (r : ∀ i, Recode E (G i))
    (j : ∀ i, Emb X ((Y i).pull (r i))) :
    Emb X ((web U Y).pull (into U r)) where
  map x := (bound_in r j x).pt
  zero _ := (bound_in r j 0).lim_pt.eq lim_zero fun i => (j i).run_zero
  dist x y := unique_real ((bound_in r j x).lim_pt.dist (bound_in r j y).lim_pt)
    tendsto_const_nhds fun i => (j i).dist_run ..
  ten {A B} x y := (bound_in r j (x ⊗ᵍ y)).lim_pt.eq
    (((bound_in r j x).lim_pt.gten (bound_in r j y).lim_pt).gact
      (fun i => (r i).zip A B)) fun i => (j i).run_ten ..
  act g x := (bound_in r j (g ▷ᵍ x)).lim_pt.eq
    ((bound_in r j x).lim_pt.gact (fun i => (r i).map g)) fun i => (j i).run_act ..

lemma lim_embInto {C : E} (x : X C) :
    Lim (fun i => (j i).run x) ((embInto U r j).run x) :=
  (bound_in r j x).lim_pt

end

end OAI.NumberTheory.HeckeWeil.G.Ultra
