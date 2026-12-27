module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Shunt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Sketch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Chains
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Rake

/-!
Reading a bare integral word in a Bank as an ordinary rational
bar chain, specializing to cycles and primitive cycles. After clearing
denominators, this covers. The bare differential gives the boundary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate
open BSD.P6.PathMark.Character

namespace BSDSpec.RegImage.Slat.Bank

variable {G H : Type} [Group G] [Group H] (B : Bank G) {d : ℕ}

def script : Word B.Cell →+ Chain G where
  toFun w := w.run (one ·.val)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem script_single (i : B.Cell) : B.script (Word.single i) = one i.val := rfl

private theorem script_eq (w : Word B.Cell) :
    B.script w = rice (w.map (·.val)) := by
  induction w using Word.induction_on <;> simp [script_single, *]
  rfl

theorem script_inj : Function.Injective B.script :=
  fun x y h => Word.map_injective Subtype.val_injective <|
    rice_inj (by rwa [← script_eq,← script_eq])

theorem presents (w : Word B.Cell) : B.Presents w.coeff (B.script w) := by
  rw [script_eq]
  constructor
  · intro s h
    rw [rice_apply,Int.cast_ne_zero] at h
    exact Word.all_iff.mp ((Word.All.of_forall (w := w) (fun i => i.prop)).map
      (fun _ h => h)) s h
  · intro i
    rw [rice_apply,Word.coeff_map_inj _ Subtype.val_injective]

theorem script_graded (w : Word B.Cell) :
    B.script w ∈ Graded G d ↔ w.All (fun i => B.dia.deg i = d) := by
  rw [Graded,Finsupp.mem_supported,Word.all_iff]
  constructor
  · intro h i hi
    have e : B.script w i.val ≠ 0 := by rw [(B.presents w).2 i,Int.cast_ne_zero]; exact hi
    exact congrArg (fun n : ℕ => (n : ℤ)) (h (Finsupp.mem_support_iff.mpr e)).1
  · intro h s hs
    have f := Finsupp.mem_support_iff.mp hs
    let i : B.Cell := ⟨s,(B.presents w).1 s f⟩
    replace f : w.coeff i ≠ 0 := by rwa [← Int.cast_ne_zero (α := ℚ), ← (B.presents w).2]
    exact ⟨Int.ofNat_inj.mp (h i f),B.normal _ i.prop⟩

theorem script_edge (i : B.Cell) :
    B.script (B.dia.edgeWord i) = bd (one i.val) := by
  rw [bd_one,script_eq,Dia.edgeWord,Word.map_map,B.rowδ]
  ext
  rw [rice_apply,Word.coeff_slip,ofIntegral_apply]

theorem script_erase (w : Word B.Cell) :
    B.script (B.dia.eraseWord w) = bd (B.script w) := by
  unfold Dia.eraseWord
  induction w using Word.induction_on <;> simp [script_edge,script_single, *]

theorem script_zero (w : Word B.Cell) : B.script w = 0 ↔ w = 0 := by
  rw [← map_zero B.script, B.script_inj.eq_iff]

theorem script_cycle (w : Word B.Cell) :
    B.script w ∈ Cycle G d ↔
      w.All (fun i => B.dia.deg i = d) ∧ B.dia.eraseWord w = 0 := by
  simp [Cycle,script_graded,← script_erase,script_zero]

def roll : B.dia.Ink d →+ Cycle G d where
  toFun z := ⟨B.script z.word, (B.script_cycle _).mpr ⟨z.degree,z.word_closed⟩⟩
  map_zero' := Subtype.ext (map_zero B.script)
  map_add' z w := Subtype.ext (map_add B.script z.word w.word)

theorem val_roll (z : B.dia.Ink d) : (B.roll z).val = B.script z.word := rfl

theorem roll_inj : Function.Injective (B.roll (d := d)) :=
  fun _ _ e => Dia.Intro.ext _ _ <| B.script_inj (congrArg Subtype.val e)

theorem roll_of_cycle (w : Word B.Cell) (hw : B.script w ∈ Cycle G d) :
    ∃ z : B.dia.Ink d, z.word = w :=
  ⟨B.dia.ink _ w ((B.script_cycle w).mp hw).1 ((B.script_cycle w).mp hw).2, rfl⟩

theorem presents_word {z : B.Cell → ℤ} {x : Chain G} (hz : B.Presents z x) :
    ∃ w : Word B.Cell, B.script w = x := by
  let w := Word.slip (Finsupp.ofSupportFinite z (Set.toFinite _))
  refine ⟨w, ?_⟩
  ext s
  by_cases h : s ∈ B.set
  · let i : B.Cell := ⟨s,h⟩
    change B.script w i.val = x i.val
    rw [(B.presents w).2,hz.2]
    simp [w,Word.coeff_slip]
  · rw [not_ne_iff.mp (mt ((B.presents w).1 s) h),not_ne_iff.mp (mt (hz.1 s) h)]

theorem presents_roll {z : B.Cell → ℤ} {x : Cycle G d} (hz : B.Presents z x.val) :
    ∃ u, B.roll u = x := by
  obtain ⟨w,h⟩ := B.presents_word hz
  obtain ⟨u,rfl⟩ := B.roll_of_cycle w (by rw [h]; exact x.prop)
  exact ⟨u,Subtype.ext h⟩

def port (β : Primitive G d) (z : B.Cell → ℤ) (hz : B.Presents z β.val) : B.dia.Ink d :=
  (B.presents_roll (x := primitiveCycle d β) hz).choose

theorem roll_port (β : Primitive G d) (z hz) :
    B.roll (B.port β z hz) = primitiveCycle d β :=
  (B.presents_roll (x := primitiveCycle d β) hz).choose_spec

theorem coeff_port (β : Primitive G d) (z hz) (i : B.Cell) :
    (B.port β z hz).word.coeff i = z i := by
  rw [← Int.cast_inj (α := ℚ), ← (B.presents _).2, ← val_roll, roll_port]
  exact hz.2 i

variable {B}

theorem covers' {x : Chain G} (hx : x ∈ Graded G d) :
    ∃ B : Bank G, B.LE d ∧ ∃ k : ℚ, k ≠ 0 ∧ ∃ z, B.Presents z (k • x) := by
  rw [Graded,Finsupp.mem_supported] at hx
  obtain ⟨B,m,h⟩ := closure_le (d:=d) x.support.finite_toSet
    (fun _ h => (hx h).2) (fun _ h => (hx h).1.le)
  obtain ⟨n,hn,w,e⟩ := exists_rice x
  refine ⟨B,h,n,by exact_mod_cast hn,fun i => w.coeff i.val,?_,?_⟩
  · intro s hs
    exact m (Finsupp.mem_support_iff.mpr fun g => hs (by simp [g]))
  · intro i; rw [Int.cast_smul_eq_zsmul,← e]; rfl

theorem covers (β : Primitive G d) :
    ∃ B : Bank G, B.LE d ∧ ∃ k : ℚ, k ≠ 0 ∧ ∃ z, B.Presents z (k • β.val) :=
  covers' β.prop.1.1

@[elab_as_elim]
theorem unroll {motive : Cycle G d → Prop} (x)
    (smul : ∀ (c : ℚ) y, motive y → motive (c • y))
    (roll : ∀ (B : Bank G) z, motive (B.roll z)) :
    motive x := by
  obtain ⟨B,_,k,hk,z,hz⟩ := covers' x.prop.1
  obtain ⟨u,e⟩ := B.presents_roll (x := k • x) hz
  have h := smul k⁻¹ _ (roll B u)
  rwa [e,inv_smul_smul₀ hk] at h

theorem fades (x : Cycle G d) (hx : x.val ∈ Boundary G d) :
    ∃ (B : Bank G) (z : B.dia.Ink d), z.Fades ∧ ∃ c : ℚ, x = c • B.roll z := by
  obtain ⟨y,h,g⟩ := hx
  obtain ⟨B,_,k,hk,w,r⟩ := covers' h
  obtain ⟨v,hv⟩ := B.presents_word r
  have a := (B.script_graded v).mp (hv.symm ▸ (Graded G (d+1)).smul_mem k h)
  have b : B.script (B.dia.eraseWord v) = (k • x).val := by
    rw [script_erase,hv,map_smul,g]; rfl
  obtain ⟨z,e⟩ := B.roll_of_cycle (d := d) _ (by rw [b]; exact Subtype.prop _)
  refine ⟨B,z,⟨v,by push_cast at a; exact a,e.symm⟩,k⁻¹,?_⟩
  have eq : B.roll z = k • x := Subtype.ext (by rw [val_roll,e,b])
  rw [eq,inv_smul_smul₀ hk]

namespace Into

variable {C : Bank H} {f : G →* H} (h : B.Into C f)

theorem script_cell (w : Word B.Cell) :
    C.script (w.map h.cell) = push f (B.script w) := by
  induction w using Word.induction_on <;> simp [script_single,push_one, *]
  rfl

def transmit (z : B.dia.Ink d) : C.dia.Ink d :=
  (z.tag f.toFunctor).push h.move

theorem roll_transmit (z : B.dia.Ink d) :
    C.roll (h.transmit z) = pushCycle d f (B.roll z) :=
  Subtype.ext (h.script_cell z.word)

theorem roll_id {C : Bank G} (h : B.Into C (.id G)) (z : B.dia.Ink d) :
    C.roll (h.transmit z) = B.roll z := by
  rw [roll_transmit]
  exact Subtype.ext (push_id _)

end Into
end BSDSpec.RegImage.Slat.Bank

end OAI.NumberTheory.BirchSwinnertonDyer
