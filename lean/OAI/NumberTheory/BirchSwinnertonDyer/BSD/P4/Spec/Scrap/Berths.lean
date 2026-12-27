module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Release
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Scrap.Drive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Plant.Berths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Laws.Subdivision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Vase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondWheel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Whole

/-! # The endpoint lanes as sums of quotients -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec.Ports
open scoped ENNReal

namespace BSD.P4.Spec
open Depth P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


namespace Scrap

open Rope P3 P3.Stars BSDSpec.Ports.Plant
local notation "Tile" => BSDSpec.Ports.Test

variable {P : Config}


abbrev blossom (a : Port) : Petal := ⟨a.face,a.root,a.mem⟩
abbrev flowerAt (P : Config) (a : Port) := (blossom a).dot P

theorem budding (P : Config) (a : Port) (i h) :
    (flowerAt P (a.erase i h)).Graft (flowerAt P a) i :=
  (Petal.add (a := blossom a) h).graft P

def Aligned (P : Config) : Prop := ∀ t, P.window 0 t = Port.wind t

variable (ha : Aligned P)

theorem arrives (ha : Aligned P) (a : Port) (b : Tile) :
    a.sends b ↔ (flowerAt P a).Restrict (flash P b) := by
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨g,f,fun i hi t => ?_⟩
    change b.wind i t ≤ P.window 0 t
    rw [ha]
    exact h i (Finset.mem_erase.mpr ⟨hi.2,hi.1⟩) t
  · rintro h
    refine ⟨h.center,h.sub,fun i hi t => ?_⟩
    obtain ⟨q,r⟩ := Finset.mem_erase.mp hi
    rw [← ha]
    exact h.wind (i:=i) ⟨r,q⟩ t

theorem calls (ha : Aligned P) {a : Port} {b : Tile} (h : a.sends b) :
    flowerAt P a ≤ flash P b :=
  ((arrives ha _ _).mp h).le

section
variable {C : Type*} [Category* C] [Preadditive C] {X : Slice (short P) C}

/-- On each face-locus of receivers, the long star represents sections
even across restriction to short stars. -/
theorem endpointUP (l : X.Laws) (a) (p : Tile → Prop)
    (hp : p = (fun _ => True) ∨ p = (fun b => b.face = Port.face a))
    {Z : C} (w : ∀ b, a.sends b → p b → (Z ⟶ X.obj (flash P b)))
    (hw : ∀ {b c} (g : b ≤ c) (h u k v),
      w b h u ≫ X.arr (flash_mono P g) = w c k v) :
    ∃! e : Z ⟶ X.obj (flowerAt P a),
      ∀ b h u, e ≫ X.arr (calls ha h) = w b h u := by
  obtain ⟨q,hqa,hp⟩ : ∃ q : Finset ℕ → Prop, q a.face ∧ ∀ b, p b ↔ q b.face :=
    hp.elim (by rintro rfl; exact ⟨fun _ => True, trivial, fun _ => Iff.rfl⟩)
      (by rintro rfl; exact ⟨(· = a.face), rfl, fun _ => Iff.rfl⟩)
  let d := flowerAt P a
  let S := fun b : Rope.Test P => d.Restrict b ∧ q b.face
  have sd : S d := ⟨.refl d,hqa⟩
  have hs : ∀ ⦃b c : Rope.Test P⦄, S b → Trim b.val c.val → S c := by
    rintro b c ⟨r,t⟩ u
    have v : b.Restrict c := ⟨u.face.le,u.root,fun _ h => u.wind _ h ()⟩
    exact ⟨r.trans v, (congrArg q u.face).mp t⟩

  have span : Span base (base.Short (1/2)) (short P) (1/2) :=
    (Stage.short _ (by norm_num)).span' (Domain.short _ (by linarith [P.large])) (fits P)
  let s : Section l.system S (X.obj d) :=
    ⟨fun _ t => X.arr t.1.le, fun g t _ => l.arr_arr t.1.le g.le⟩
  have slim : s.Represents := by
    constructor
    · intro U f g h
      have : f ≫ X.arr sd.1.le = g ≫ X.arr sd.1.le := h d sd
      simpa [l.arr_refl] using this
    · exact fun y => ⟨y.proj d sd,fun b t => y.w (homOfLE t.1.le) sd t⟩
  have sn : (s.narrow span.incl le_rfl).Represents :=
    (s.narrow_represents _ _ (span.narrow l.subdivision S hs)).mpr slim

  have ht (b : Tile) : S (flash P b) ↔ a.sends b ∧ p b :=
    and_congr (arrives ha _ _).symm (hp b).symm
  obtain ⟨e,he⟩ := sn.liftExists (U := Z)
    ⟨fun b t => w (rock.symm b) ((ht (rock.symm b)).mp t).1 ((ht (rock.symm b)).mp t).2,
      fun g _ _ => hw (rock.symm.monotone g.le) ..⟩
  refine ⟨e,fun b h u => he (rock b) ((ht _).mpr ⟨h,u⟩),fun f hf => sn.hom_ext fun b t => ?_⟩
  obtain ⟨h,u⟩ := (ht (rock.symm b)).mp t
  exact (hf (rock.symm b) h u).trans (he b t).symm

end

namespace Driver
variable {R : Context} {S : Finset Nat.Primes} {A : Ensemble R S} (m : Driver P A)

def endpoints (x : Entries S) : Endpoints (m.frame.obj x) where
  E a := (m.sys x).obj (flowerAt P a)
  proj _ _ h := (m.sys x).arr (calls ha h)
  ins a i h := (m.sys x).arr (budding P a i h).le
  constant _ _ h := m.still x (.arr (calls ha h)) h.1
  fixed a i h := m.still x (.arr (budding P a i h).le) rfl
  cone _ _ _ g h _ := (m.laws x).arr_arr (calls ha h) (flash_mono P g.le)
  inserted a i h _ u _ := (m.laws x).arr_arr (budding P a i h).le (calls ha u)
  limit a p hp _ _ _ H _ _ w hw :=
    endpointUP ha ((m.laws x).toLaws.map H) a p hp w
      (fun g => hw (homOfLE g))


/-- Absolute quotient UP from keeping the whole residual. -/
lemma fullQuotient {C : Type*} [Category* C] [Preadditive C] {X : Sys P C}
    {T : ℤ → C} {L : Lines X T} (l : L.Full)
    {n : ℤ} {Z} (w : ∀ r, X.cell 0 n r ⟶ Z)
    (hw : ∀ r i h, X.arr (budding P (.top n r) i h).le ≫ w r = 0) :
    ∃! e : T n ⟶ Z, ∀ r, L.give n r ≫ e = w r := by
  refine ⟨∑ r, L.take n r ≫ w r, ?_, ?_⟩
  · intro r
    have he : X.residual 0 n r ≫ w r = w r :=
      Sys.Laws.residual_post _ fun i hi => hw r i (Finset.mem_erase.mpr ⟨hi.2,hi.1⟩)
    rw [Preadditive.comp_sum, Finset.sum_eq_single r _ (by simp)]
    · exact (by rw [← he,l.diag_assoc])
    · intro s _ ne
      rw [l.off_assoc ne.symm]
      exact Limits.zero_comp
  · rintro e he
    change ∀ r, L.give n r ≫ e = _ at he
    conv_lhs => rw [← Category.id_comp e, ← l.total n, Preadditive.sum_comp]
    simp only [Category.assoc,he]

structure Loads : Prop where
  full (x) : (m.lines x).Full
  kills (x n r i h) :
    (m.sys x).arr (budding P (.top n r) i h).le ≫ (m.lines x).give n r = 0

def berth (k : m.Loads) (x : Entries S) (n : ℤ) :
    Berth (m.endpoints ha x) n ((A.obj x).R n) where
  give := (m.lines x).give n
  take := (m.lines x).take n
  constant _ := ⟨m.give .., m.take ..⟩
  split := (k.full x).total n
  off _ _ := (k.full x).off
  kills := k.kills x n
  quotient _ _ _ H _ _ w hw := fullQuotient ((k.full x).map H) w hw

variable [A.Additive]

include ha in
lemma berths (k : m.Loads) : m.flower.Berths := by
  refine ⟨m.endpoints ha, m.berth ha k, ?_⟩

  intro (x : Entries S) (y : Entries S) f
  change ∃ g : ∀ a, (m.sys x).obj (flowerAt P a) ⟶ (m.sys y).obj (flowerAt P a),
    (∀ a b h, g a ≫ (m.sys y).arr (calls ha (a := a) (b := b) h) =
      (m.sys x).arr (calls ha h) ≫ (Relative.act m.frame x y f).app b) ∧
    ∀ n r, g (.top n r) ≫ (m.lines y).give n r =
        (m.lines x).give n r ≫ (Relative.act A x y f).f n ∧
      (m.lines x).take n r ≫ g (.top n r) =
        (Relative.act A x y f).f n ≫ (m.lines y).take n r
  induction f using _root_.TensorProduct.inductionOn with
  | tmul z f =>
    let t : x ⟶ y := ⟨⟨f⟩⟩
    rw [Relative.act_tmul,Relative.act_tmul]
    refine ⟨fun a => z • (m.op t).app _,fun a b h => ?_,fun n r => ⟨?_,?_⟩⟩
    · exact (Linear.smul_comp ..).trans ((congrArg (z • ·)
        ((m.op t).arr (calls ha h)).symm).trans (Linear.comp_smul ..).symm)
    · exact (Linear.smul_comp ..).trans ((congrArg (z • ·)
        ((m.inter t).give n r).symm).trans (Linear.comp_smul ..).symm)
    · exact (Linear.comp_smul ..).trans ((congrArg (z • ·)
        ((m.inter t).take n r)).trans (Linear.smul_comp ..).symm)
  | add _ _ ih jh =>
    rw [map_add,map_add]
    obtain ⟨g,hg,ig⟩ := ih
    obtain ⟨k,hk,ik⟩ := jh
    refine ⟨fun a => g a + k a,fun a b h => ?_,fun n r => ⟨?_,?_⟩⟩
    · rw [Preadditive.add_comp,hg _ _ h,hk _ _ h]; exact (Preadditive.comp_add ..).symm
    · rw [Preadditive.add_comp,(ig _ _).1,(ik _ _).1]; exact (Preadditive.comp_add ..).symm
    · erw [Preadditive.comp_add,(ig _ _).2,(ik _ _).2]; exact (Preadditive.add_comp ..).symm

end Driver
end Scrap
end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
