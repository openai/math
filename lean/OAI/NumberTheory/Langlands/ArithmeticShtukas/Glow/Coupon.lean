module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Charts
public import OAI.NumberTheory.Langlands.Cuts.Coh
import OAI.NumberTheory.Langlands.AFExact

/-!
# Coupon

Transfer joint epimorphicity along a paid reading.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open scoped Ac

section
variable {A B : Ac.{0}} {X Y Z U V W : A} {f : Mor X Z} {g : Mor Y Z}

def Wins (f : Mor X Z) (g : Mor Y Z) :=
  ∀ ⦃T⦄ (q : Mor Z T), f ≫ₐ q = 0 → g ≫ₐ q = 0 → q = 0

variable [Abel A] [Abel B]

theorem Wins.map (w : Wins f g) {F : AF A B} (h : F.Exact) :
    Wins (F.map f) (F.map g) := by
  have t := (bip.desc f g).exact_range
  have e := h.map_epic (t.epic_iff.mpr (w _
    (by rw [← bip.inl_desc_seq f g, t.seq_eq_zero, Mor.seq_zero])
    (by rw [← bip.inr_desc_seq f g, t.seq_eq_zero, Mor.seq_zero])))
  intro T q a b
  apply e.cancel.mp
  rw [bip.desc,F.map_add,F.map_seq,F.map_seq,Mor.add_seq]
  simp [a,b]

theorem Wins.step (w : Wins f g) {f' : Mor U W} {g' : Mor V W}
    (i : Mor X U) (j : Mor Y V) (k : Mor Z W) (e : k.Epic)
    (hf : f ≫ₐ k = i ≫ₐ f') (hg : g ≫ₐ k = j ≫ₐ g') :
    Wins f' g' := by
  intro _ q a b
  apply e.cancel.mp
  rw [Mor.seq_zero]; apply w
  · rw [← Mor.seq_assoc,hf,Mor.seq_assoc,a,Mor.seq_zero]
  · rw [← Mor.seq_assoc,hg,Mor.seq_assoc,b,Mor.seq_zero]
end

open _root_.CategoryTheory LatticeModifications

local notation "o" => (-1/2 : ℝ)

section
variable {C : TriCat.{0}} {P : Price C} {X Y Z U V W : C} {f : X ⟶ Z} {g : Y ⟶ Z}

def Earns (P : Price C) (f : X ⟶ Z) (g : Y ⟶ Z) :=
  Wins (P.Hmap o f) (P.Hmap o g)

theorem Earns.step (w : Earns P f g) {f' : U ⟶ W} {g' : V ⟶ W}
    (i : X ⟶ U) (j : Y ⟶ V) (k : Z ≅ W)
    (hf : f ≫ k.hom = i ≫ f') (hg : g ≫ k.hom = j ≫ g') :
    Earns P f' g' := by
  apply Wins.step w (P.Hmap o i) (P.Hmap o j) (P.Hmap o k.hom)
  · have h : P.Hmap o k.inv ≫ₐ P.Hmap o k.hom = aid _ := by rw [← P.Hmap_comp,k.inv_hom_id,P.Hmap_id]
    apply Mor.Epic.of_seq (f := P.Hmap o k.inv)
    rw [h]; exact fun x => ⟨x,by simp⟩
  · rw [← P.Hmap_comp,hf,P.Hmap_comp]
  · rw [← P.Hmap_comp,hg,P.Hmap_comp]
end


variable {H : Heart} {A : Mint H} {r : ℝ}

theorem Wins.earns {X Y Z} {f : Mor X Z} {g : Mor Y Z}
    (w : Wins f g) (a : A.Good r) :
    Earns A.metal.price (A.up.map f) (A.up.map g) :=
  (w.map a.exact).step _ _ _ (IsoA.hom_epic _)
    (A.metal.price.Hiso_nat o (A.lift.map f))
    (A.metal.price.Hiso_nat o (A.lift.map g))

open Peak PIT Wall Rees Cache

variable {r' : Roster} {S : Wall.Shape r'} {K I : Type}
    {B : Machine I} {x y : Pod S B} {b : Bourse x y H K} {j : ℚ} {full : K}
    {a d : Bracket x y} {X Y : Day.Fare K A}

theorem Recorded.earns {m : X ⟶ Y} {f : Lots a d} {i : Readout b j a X} {k : Readout b j d Y}
    (h : Recorded i k m f) (v : A.Good r)
    (c : Day.Collects b j full a d f) :
    Earns A.metal.price (Y.cash full) m.tgt := by
  obtain ⟨-,g,e,z⟩ := h
  have t : Wins ((check b j d).cash full) g.tgt := fun _ => c g e
  refine (t.earns v).step k.inv.src i.inv.tgt (Row.tgtIso k.symm) ((k.inv.comm _)) ?_
  have w : Row.mapHom g A.up ≫ k.inv = i.inv ≫ m := by
    rw [← cancel_mono k.hom,Category.assoc,k.inv_hom_id,Category.assoc,z,i.inv_hom_id_assoc,Category.comp_id]
  exact congrArg (·.tgt) w


namespace Day.PassageBill

open Emission

variable {C : Ac.{0}} [Tensor C] {T : Theme I} {x : Years C T} {d : Day S x} {p : Pass x}
    [Serre.Available.{0}] {F : d.Reading p (Fare K A)}
    {b : Bourse (d.active p) d.y H K} {c : ℚ}
    {y : d.Seed p} {X : d.Pack p}

theorem rebate (k : (d.ed p).Leans)
    (w : PassageBill A b j c F) (v : A.Good r)
    (z : d.Q.Yaw) (hz : (d.ed p).head.eff z)
    (xp : d.positive p c y X) (yp : d.positive p c y (easier X z))
    (l : Collects b j full _ _ (slip y X z)) :
    Earns A.metal.price ((read F y (easier X z)).cash full)
      ((F.obj y).map ((k.fly hz).app X)).tgt := by
  have h := w.pays (Day.rebate k y X z hz) xp yp
  unfold along at h
  erw [Tape.wr_id,F.map_id,NatTrans.id_app,Category.id_comp] at h
  exact h.earns v l

end Day.PassageBill
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
