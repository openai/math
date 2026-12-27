module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Stage

/-!
# Global wide arrows from sensor operators

An operator on all cuts at a root fee. Sensor formulas present its
band applications at equal widths, with the prescribed fee.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory P4 Pin SharedCat Wide

variable {C : Context}

structure Hall (b : Cabin C) (p : Nat.Primes) (n : ℕ) (a : Spokes) (w z : Wrd Unit)
    (δ : b.bare p) (s : Ceiling) where
  solo (ps : _) : b.Solo p n a w z ps δ
  coherent (ps qs : _) : Sense.Harmonize (solo ps) (solo qs)
  fee : δ ≤ b.toll p a s

namespace Hall
variable {b : Cabin C} {p : Nat.Primes} {n : ℕ} {D : Sheet C} {a : Spokes}
variable {w z : Wrd Unit} {δ : b.bare p} {s : Ceiling}
variable (S : b.Hall p n a w z δ s)

def stage (v) : b.Stage p n a w z v δ s where
  solo t := S.solo (b.notes p a v t)
  narrows _ := S.coherent _ _
  fee := S.fee

variable (h : b.Covers D a) {c d : Ceiling}

abbrev liftLocal (v) := (S.stage v).map h

abbrev liftTop (hc : D.ClearTop a w c) (hd : D.ClearTop a z d) (e : c + s ≤ d) :=
  (h.tapeE w p n hc).run (h.tapeE z p n hd)
    ((S.solo (b.pitches p a)).app _ _ (b.chord_pay p D a S.fee e))

lemma intertwines (hc : D.ClearTop a w c) (hd : D.ClearTop a z d) (e : c + s ≤ d) :
    Intertwines (S.liftLocal h) hc hd (S.liftTop h hc hd e) where
  allows v := (S.stage v).allows h ((dialTop v c 0 |>.pay s).start (dialTop v d 0) e)
  test v j := by
    let t := j - -d v
    have x := dialTop v c t
    have y : Dial v t d (-d v) j := ⟨(neg_neg _).symm,rfl⟩
    refine ⟨t-c v,(S.stage v).allows h ((x.pay s).stop y e le_rfl),?_⟩
    exact Sense.Harmonize.sing (S.coherent _ _) (h.restrict_pin w p n hc v t)
      (h.sings_read w p n x hc le_rfl le_rfl) (h.sings_read z p n y hd le_rfl le_rfl)
      (Tape.says_run ..) (((S.stage v).broadcasts h).says x y e)

def map : D.music a w p n ⟶ D.music a z p n where
  localMap := S.liftLocal h
  fee := ⟨Fee.shift s, fun v => (S.stage v).fits h⟩
  preserves {c} hc :=
    let ⟨_,hd,e⟩ := (D.music a z p n).exists_high_ge (c+s)
    ⟨_,hd,_,S.intertwines h hc hd e⟩

lemma fits : (S.map h).Fits (Fee.shift s) := fun v => (S.stage v).fits h

lemma broadcasts (v) :
    h.Broadcasts s (fun t => S.solo (b.notes p a v t)) ((S.map h).localMap v) :=
  (S.stage v).broadcasts h

end Hall
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
