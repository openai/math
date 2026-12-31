module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Bow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Mute

/-!
# Idempotents on dynamic images
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open CategoryTheory.Langlands

open FundamentalCurve Cyc
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
  {d : Donor T.K} {n : ℕ} {X Y : B.R.N}

local notation "S" => T.atLevel d.joined
local notation "H" => T.atLevel (d.rung n)
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {A : Cloud} {G : TFun B.R.N A.N} {F : TFun A.N (FB C)}
  {f : Cantata d (G.seq F)} {k : Cantata.Fingered f}

local notation "P" => Pod.Gens.pod (Cantata.guitar f k)
variable [Subsingleton (Eval C)] [A.Central] [Wires.ExtensionKit.{0,0}]
  (L : Low.Dock A F)

variable (f)

private def sound {t : ℝ} (ht : 0 < t) (z : Pt d.p) (x : (S).sys.pred X) :=
  L.cut ht (X := G X) (f.cut z.val t x)

private theorem sound_cyl {t : ℝ} (ht : 0 < t) (z : Pt d.p) (x : (S).sys.pred X) (Y : B.R.N) :
    sound f L ht z ((S).sys.ten.cyl Y x) =
      ((A.W.eval t).map (G.mul X Y).hom).push (A.R.cyl (G Y) (sound f L ht z x)) := by
  have h : f.cut z.val t ((S).sys.ten.cyl Y x) =
      (Low.port (G.seq F) ht).cyl Y (f.cut z.val t x) :=
    (tone f z.val ht).sp_cyl Y x
  rw [Low.port_cyl] at h
  change _ = ((win t).map ((F.mul (G X) (G Y)).hom ≫ₐ F.map (G.mul X Y).hom)).push _ at h
  rw [(win t).map_seq, Mor.seq_push] at h
  unfold sound
  rw [h, ← L.cut_wr, ← L.cut_push]
  rfl

private theorem mute_sound (X : B.R.N) (hy : (S).sys.mass Y = 1) :
    ∃ i : IsoA (A.W.wire (G (X ⊗ₒ Y))) (A.W.wire (G X)),
      ∀ t (ht : 0 < t) (z : Pt d.p) (x : (S).sys.pred X),
      (A.W.coeff i.hom t).push (sound f L ht z ((S).sys.ten.cyl Y x)) = sound f L ht z x := by
  obtain ⟨i,h⟩ := mute (G X) ((song_rank L f _).trans hy)
  refine ⟨(A.W.wire.iso (G.mul X Y)).symm.trans i, fun t ht z x => ?_⟩
  rw [sound_cyl]
  change (A.W.coeff (A.W.wire.map (G.mul X Y).inv ≫ₐ i.hom) t).push _ = _
  rw [A.W.coeff_seq, A.W.coeff_wire, Mor.seq_push,
    ← Mor.seq_push ((A.W.eval t).map (G.mul X Y).hom),
    ← (A.W.eval t).map_seq, (G.mul X Y).hom_inv, (A.W.eval t).map_aid, Mor.aid_push]
  exact h t _ ((L.link ht).free _)

variable {f}

theorem split (tr : UniversalTransverse T.D.sub.sys.mass)
    (x : (S).sys.pred X) (hx : (H).mem ((S).incl x)) :
    ∃ m : Pt d.p → A.W.Mat (G X) (G X),
      (P).At n m ∧
      ∀ z, m z ≫ₐ m z = m z ∧ ∀ t (ht : 0 < t),
        (A.W.coeff (m z) t).range = L.cut ht (f.cut z.val t x) := by
  let y : (H).sys.pred X := ⟨_,hx⟩
  obtain ⟨W,Y,p,hW,hp⟩ := bow_chord (rung_tr tr) y
  obtain ⟨i,hi⟩ := mute_sound f L X hW
  obtain ⟨m,hp,hm⟩ := bow_proj L (k := k) _ p hp
  refine ⟨_, (P).at_seq ((P).at_const n i.inv) ((P).at_seq hp ((P).at_const n i.hom)),
    fun z => ⟨?_, fun t ht => ?_⟩⟩
  · rw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc i.hom, i.hom_inv, Mor.aid_seq,
      ← Mor.seq_assoc (m z), (hm z).1]
  rw [A.W.coeff_seq, A.W.coeff_seq]
  have inv : (A.W.coeff i.inv t).Epic := ((A.W.win t).iso i.symm).hom_epic
  rw [inv.range_seq, Mor.range_seq, (hm z).2 t ht, climb.app_cyl]
  exact hi t ht z x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
