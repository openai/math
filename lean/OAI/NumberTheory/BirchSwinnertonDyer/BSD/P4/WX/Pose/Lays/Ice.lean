module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ViewerMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.BandFormula

/-!
# Unary bands on sensors

Coefficient operations and Betti rows, read on the sensor slot.
Result `UV`: sensor admits the payload; fee condition;
viewer peer formula for the band app.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {p q : W.Pose} {X Y : W.α → Ribbon}
    {x y : W.α → Wrd Unit}
    (hx : p.Lays (fun i => (X i).tag (x i)))
    (hy : p.Lays (fun i => (X i).tag (y i)))
    {A B : Primary} {c : W.α → ℝ}
    (tx : p.Lays (fun i => (X i).prim A (c i)))
    (ty : p.Lays (fun i => (X i).prim B (c i)))
    (tb : p.Lays (fun i => (X i).betti A.obj))
    (ts : p.Lays (fun i => (X i).tag 1))
    (s : W.Probe)

attribute [local irreducible] Γ Γmap

variable (v : W.Plc) {a : W.Cap} {k : W.Depth} (l : W.Depth)
    (ha : v.get a = -k)

/-- Read a band arrow by a unary on the marked slot. -/
structure UV
    (m : (((X s.i).tag (x s.i)).wide C).band (v s.i) ⟶
      (((X s.i).tag (y s.i)).wide C).band (v s.i))
    (f : WOp (p.face x s.i) (p.face y s.i)) : Prop where
  start : m.Allows (k s.i) (k s.i)
  stop : m.Allows (l s.i) (l s.i)
  admits : f.Admits s.sense (hx.bCuts s v k l)
  fee : hx.sTop s a + STw.ofTT s.p f.cost ≤ hx.sTop s a
  peer : (hx.markChart s v l ha).peer (hy.markChart s v l ha)
    ((f.eval s.sense (hx.bCuts s v k l)).Γ.app _ _ fee) =
    s.raw.map (m.app start stop)

lemma uv_of_onR {m} {f : p.FaceOp x y}
    (hf : W.station.Has (hx.frost v (l-k)) 0 f)
    (e : hx.OnR hy v l l ha ha m (hx.frostR hy v a (l-k) f)) :
    hx.UV hy s v l ha (m s.i) (f s.i) where
  start := e.start s.i
  stop := e.stop s.i
  admits := hf.admits s
  fee := (hf.rel s).fee (hx.same_top hy a)
  peer := peer_onR s e ((hf.rel s).comm _ _ (hx.same_top hy a))

abbrev UVBand (v : W.Plc) (k l : W.Depth) (m f) :=
  hx.UV hy s v l (v.get_single (-k)) m f

variable {hx hy s v l} in
lemma UV.peer_band {m f} (h : hx.UVBand hy s v k l m f) :
    (hx.bandChart s v k l).peer (hy.bandChart s v k l)
      ((f.eval s.sense (hx.bCuts s v k l)).Γ.app _ _ h.fee) =
      s.raw.map (m.app h.start h.stop) := by
  rw [← markChart_single, ← markChart_single]
  exact h.peer

variable [Nonempty W.α]

section Unary
variable {f} (light : W.b.Light) (hf : Wrd.UnaryCtrl W.b.u x y f)
include light hf

lemma uv_unary :
    hx.UV hy s v l ha
      ((Ribbon.paint C ((X s.i).tag (x s.i)) ((X s.i).tag (y s.i)) (f s.i)).localMap (v s.i))
      (p.unary f s.i) :=
  hx.uv_of_onR hy s v l ha (hx.unary_has_mark hy light hf v _)
    (hx.onR_unary hy light hf v l ha)

lemma uv_arrow (e : ∀ i, (x i).coeff.IsEquivariant (y i).coeff (f i)) :
    hx.UV hy s v l ha
      ((Ribbon.arrow C ((X s.i).tag (x s.i)) ((X s.i).tag (y s.i)) (f s.i)).localMap (v s.i))
      (p.unary f s.i) :=
  hx.uv_of_onR hy s v l ha (hx.unary_has_mark hy light hf v _)
    (hx.onR_arrow hy light hf v e l ha)

end Unary

lemma uv_primary (g : A.obj ⟶ B.obj) :
    tx.UV ty s v l ha
      ((Ribbon.arrow C ((X s.i).prim A (c s.i)) ((X s.i).prim B (c s.i)) g.matrix).localMap (v s.i))
      (WAtom.coeff (.ins (.plus A) p.root (c s.i)) (.ins (.plus B) p.root (c s.i))
        g.matrix).op :=
  tx.uv_arrow ty s v l ha tx.primary_light (.primary g tx.primary_lin)
    (fun _ => g.isEquivariant)

section Betti

variable (eq : W.north.get a = -k)

lemma uv_bettiOut :
    tx.UV tb s W.north l eq
      (Ribbon.bres C ((X s.i).prim A (c s.i)) ((X s.i).betti A.obj))
      (p.flashOut A c (W.span (l-k)) s.i) :=
  tx.uv_of_onR tb s W.north l eq (tx.frost_has (tx.flashOut_pin _))
    (tx.onR_bettiOut tb l eq)

lemma uv_betaRow (j) :
    tx.UV ts s W.north l eq
      (Ribbon.betaRow C (X s.i) A (c s.i) j)
      (p.flashRow A c (W.span (l-k)) j s.i) :=
  tx.uv_of_onR ts s W.north l eq (tx.frost_has (tx.flashRow_pin _ j))
    (tx.onR_betaRow ts j l eq)

lemma uv_bettiIn (short : W.FlashShort c (l-k)) :
    tb.UV tx s W.north l eq
      (Ribbon.bres C ((X s.i).betti A.obj) ((X s.i).prim A (c s.i)))
      (p.flashIn A c (W.span (l-k)) s.i) :=
  tb.uv_of_onR tx s W.north l eq (tb.frost_has (tx.flashIn_pin short))
    (tx.onR_bettiIn tb l eq short)

lemma uv_betaCol (short : W.FlashShort c (l-k)) (j) :
    ts.UV tx s W.north l eq
      (Ribbon.betaCol C (X s.i) A (c s.i) j)
      (p.flashCol A c (W.span (l-k)) j s.i) :=
  ts.uv_of_onR tx s W.north l eq (ts.frost_has (tx.flashCol_pin short j))
    (tx.onR_betaCol ts j l eq short)

end Betti

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays
