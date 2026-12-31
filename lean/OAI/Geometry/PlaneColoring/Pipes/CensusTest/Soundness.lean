module

public import OAI.Geometry.PlaneColoring.Pipes.CensusTest.Census
public import OAI.Geometry.PlaneColoring.Pipes.Wire.Rules
public import OAI.Geometry.PlaneColoring.Book.View
import OAI.Geometry.PlaneColoring.Pipes.Tree.Traversal
import OAI.Geometry.PlaneColoring.Pipes.ArrayPlan
import OAI.Geometry.PlaneColoring.Pipes.Score.Naturality
import OAI.Geometry.PlaneColoring.Regal.MeshFacts

/-! Semantic pipe census by layer equality. -/

noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.CensusTest
open Fan Book Pipes.Tree Regal

lemma sign_iff (v : Bool) (P : Prop) : sign v P ↔ (P ↔ v) := by cases v <;> simp [sign]

lemma get_byte (w : BitVec 64) (j b : BitVec 3) :
    (byteAt w j).getLsbD b.toNat = w.getLsbD (j ++ b).toNat := by
  have hb : b.toNat < 8 := b.isLt
  rw [byteAt, BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and,
    Nat.zero_add, BitVec.getLsbD_ushiftRight]
  congr 1; clear hb; revert j b; decide

def byte (x : Layer) (j : BitVec 5) (v : BitVec 8) : Prop :=
  ∀ b : BitVec 3, j ++ b < 171 → sign (v.getLsbD b.toNat) (x.bit (j ++ b))

def word (x : Layer) (k : BitVec 2) (w : BitVec 64) : Prop :=
  ∀ j : BitVec 3, byte x (k ++ j) (byteAt w j)

lemma layer_ext {x y : Layer} (h : ∀ p : Peg, p < 171 → x.bit p = y.bit p) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  have a : n < 2^8 := Nat.lt_trans hn (by decide)
  let p := BitVec.ofNat 8 n
  have e : p.toNat = n := by simp [p]; exact a
  rw [← e]
  apply h
  change p.toNat < 171; rwa [e]

lemma pins_eq {x : Layer} {n : Node} {f : Bool}
    (h : ∀ k, k < 3 → word x k (chunk n f true k)) :
    x = pins n f true := by
  apply layer_ext
  intro p hp
  obtain ⟨hk, e, e'⟩ :
      p.extractLsb' 6 2 < 3 ∧
      (p.extractLsb' 6 2 ++ p.extractLsb' 3 3 ++ p.extractLsb' 0 3) = p ∧
      (p.extractLsb' 3 3 ++ p.extractLsb' 0 3) = p.extractLsb' 0 6 := by revert p; decide
  have b := h _ hk (p.extractLsb' 3 3) (p.extractLsb' 0 3) (by rwa [e])
  rw [sign_iff, get_byte, e, e'] at b
  rw [pins_bit hp]; exact Bool.eq_iff_iff.mpr b

variable {H : Cover}

def endRead (p : Plan) (s : Score H) (i : p.Slot) (f : Bool) :=
  Wire.read p s i (pos f) (side f)

lemma twins (p : Plan) (hl : p.lot = 105) (s : Score H) (i : p.Slot) :
    Wire.Twins (endRead p s i) := by
  apply Wire.pair_twins p s i (v := rootV) (d := 0)
  rw [hl]
  unfold Schema.Step D.ok V.safe V.safeAt SafeCoeff
  decide

variable [H.Good] [H.HasParity]

def sig (p : Plan) (s : Score H) : CensusSig p.stage where
  toWireSig := Wire.sig p s
  std i t := s.sig (p.point i rootV) = t.sig
  byte i f := byte (Layer.see (endRead p s i f))
  word i f := word (Layer.see (endRead p s i f))

variable {p : Plan} {s : Score H}

lemma layer_eq {i q f} (h : same (sig p s) i q f) :
    Layer.see (endRead p s i f) = pins (leaf q) f true :=
  pins_eq h

lemma pipe_eq [Sound] (hl : p.lot = 105) {i} {q : Q} (hq : q.valid)
    (a : same (sig p s) i q false) (b : q.on → same (sig p s) i q true) :
    q.decode = endRead p s i false := by
  have e := (leaf_check q hq).2.2
  have h : Layer.see q.decode = Layer.see (endRead p s i false) := by
    rw [layer_eq a, e.1.1, Layer.here_eq]
  apply Layer.ext_pipe h
  intro on
  have qo := q.decode_on.mp on
  rw [twins p hl s i ((Layer.ext_endpoint h).2.2.mp on), layer_eq (b qo)]
  rw [ite_eq_left qo] at e
  rw [e.2.1, Layer.there_eq qo]

lemma mask_bit (m : Book.Mask) {a : C} (ha : a < 6) :
    color a ∈ paletteOf m ↔ m.getLsbD a.toNat := by
  simpa only [ha, true_and, mask_paletteOf] using (Layer.get_mask (paletteOf m) a).symm

lemma rules [Sound] (hl : p.lot = 105)
    (miss : ∀ (q : Q), q.valid → ∀ i, q.decode ≠ endRead p s i false) :
    Rules (sig p s) where
  wire := Wire.rules p s
  next t a b ha hb := by
    intro i e; rw [sign_iff]
    change (s.sig (p.point i rootV)).next (color a) (color b) ↔ _
    rw [show s.sig _ = t.sig from e]
    change t.next (codeC (color a)) (codeC (color b)) ↔ _
    rw [codeC_color ha, codeC_color hb]
  pal t a ha := by
    intro i e; rw [sign_iff]
    change color a ∈ (s.sig (p.point i rootV)).pal ↔ _
    rw [show s.sig _ = t.sig from e]
    exact mask_bit _ ha
  mark t a ha := by
    intro i e; rw [sign_iff]
    change color a ∈ (s.sig (p.point i rootV)).mark ↔ _
    rw [show s.sig _ = t.sig from e]
    exact mask_bit _ ha
  byte _ _ _ := fun _ h => h
  word _ _ _ := fun _ h => h
  exclude q hq := fun i ⟨a, b⟩ => miss q hq i (pipe_eq hl hq a b)

@[expose] public def Verified : Prop :=
  ∀ {st} (x : CensusSig st), Rules x → Query x

variable [Sound]

lemma pipe_std (verified : Verified) {x t} (hx : s.sig x = Ty.sig t) (a : Ang) :
    ∃ q : Q, q.valid ∧ q.decode = s.pipe x a := by
  obtain ⟨p, l, ix, base, first, _⟩ := ArrayPlan.exists_plan false x 0
    (show 0 = gapI (gap a a) by rw [gap_self]; rfl)
  by_contra! h
  have r : Rules (sig p s) := by
    apply rules l
    intro q hq i
    change q.decode ≠ s.pipe (p.point i rootV) (p.angle i 0)
    rw [MeshFacts.point_root, base, first]
    exact h q hq
  have lt : t.setWidth 32 < 4 := (by decide : ∀ t : Ty, t.setWidth 32 < 4) t
  apply verified (sig p s) r (t.setWidth 32) lt trivial l ix p.home
  have e : ∀ t : Ty, (t.setWidth 32).setWidth 2 = t := by decide
  rw [e]
  change s.sig (p.point p.home rootV) = _
  rwa [MeshFacts.point_root, base]

public theorem pipe_in (verified : Verified) (v : View s) (a : Ang) :
    ∃ p : Q, p.valid ∧ p.decode = (s.pipe v.x a).turn v.f.frame := by
  rw [← Score.turn_pipe]
  exact pipe_std verified (by rw [Score.turn_sig, v.std]) _

end OAI.Geometry.PlaneColoring.Pipes.CensusTest
