module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PinRelay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Ice

/-!
# Primary and archimedean reading formulas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4

namespace WX.Pose.Lays
open SharedCat P2

variable {C : Context} {W : WX C} {p : W.Pose} {X : W.α → Ribbon}
variable {x y : W.α → Wrd Unit} {s : W.Probe}
variable {hx : p.Lays (fun i => (X i).tag (x i))} {hy : p.Lays (fun i => (X i).tag (y i))}
variable {v : W.Plc} {a : W.Cap} {k l : W.Depth} {ha : v.get a = -k}

lemma UV.ferry {m f} (h : hx.UV hy s v l ha m f) :
    hx.Ferry hy s v l l ha ha m f where
  start := h.start
  stop := h.stop
  restr := s.sense.restr_self _
  admits := h.admits
  fee := h.fee
  peer := by
    -- Both lists defeq
    erw [Sense.res_self, Γmap_id, NatTrans.id_app, Category.id_comp]
    exact h.peer

end WX.Pose.Lays

abbrev Primary.pitch (A : Primary) (c : ℝ) : Wrd Unit :=
  .ins (.plus A) () c

end BSD.P4

namespace BSD.P3.Raw.Cabin.Covers
open P4 Pin

variable {C : Context} {b : Cabin C} {D : Sheet C} {a : Spokes}
variable (h : b.Covers D a)
variable (p : Nat.Primes) (n : ℕ)
variable {o : Ceiling} {v : Place ℚ} {k : ℝ} (l : ℝ)

local instance color_unit : Nonempty b.W.α := ⟨()⟩

lemma relay_primary {A B : Primary} (f : A.obj ⟶ B.obj) (c : ℝ) (e : o v = -k) :
    h.Relay h (A.pitch c) (B.pitch c) p n l l e e
      ((D.deckMap (A := A) (B := B) a f c p n).localMap v)
      (WAtom.coeff (.ins (.plus A) (b.axis a.root) c)
        (.ins (.plus B) (b.axis a.root) c) f.matrix).op :=
  h.relay_of_ferry h _ _ p n l l e e
    (WX.Pose.Lays.uv_primary (X := fun _ => D.ribbon a) (c := fun _ => c)
      (A := A) (B := B) (h.lays (A.pitch c)) (h.lays (B.pitch c))
      (b.micProbe p n) (b.plc0 v) (b.dp0 l) (b.get0 e) f).ferry

lemma relay_betaRow (A : Primary) (c : ℝ) (j : A.obj.ι) (e : o (.infinite ratInf) = -k) :
    h.Relay h (A.pitch c) 1 p n l l e e
      (Ribbon.freezeLocal p n (Ribbon.betaRow C (D.ribbon a) A c j))
      (WOp.prismRow A (b.axis a.root) c ⟨max (l-k) 0,le_max_right ..⟩ j) :=
  h.relay_of_ferry h _ _ p n l l e e
    (WX.Pose.Lays.uv_betaRow (X := fun _ => D.ribbon a) (c := fun _ => c)
      (A := A) (h.lays (A.pitch c)) (h.lays 1)
      (b.micProbe p n) (b.dp0 l) (b.get0 e) j).ferry

end BSD.P3.Raw.Cabin.Covers

end OAI.NumberTheory.BirchSwinnertonDyer
