module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Travel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Wing

/-!
Stop extension through evaluations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open _root_.CategoryTheory DG DG.Brand Carousel

variable {I : Type} {V W Z : Venue I}
set_option backward.isDefEq.lazyProjDelta false

namespace Wing

variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]
variable [Nonempty I] [SeatLaw]
    {x : Book V} {y : Book W} {z : Book Z} {K : DGCat.{0}}
    [Stable W.C] [Stable W.P] [Stable W.O]
    [Stable K] [Stable Z.A] [Stable Z.O]
    {b : Wing r K V.toPier W.toPier Z.toPier}
    {S : Diag seq (cpx r) → Prop} {j : Enh (cpx r) K}
    {pa : Price Z.A.triCat} {po : Price Z.O.triCat} {p : Price z.cat.triCat}
    {L : r → Passport V W} {M : Passport W Z}
    {ac : Set (Price W.C.triCat)} {ae : Set (Price W.P.triCat)}
    {s : Schedule V}

theorem Flies.passage
    (fly : b.Flies (fun q => (L q).toLeg) M.toLeg S j pa po)
    (route : Route S j) (c : Stop.Fare z pa po p)
    (hx : x.Fits) (hy : y.Fits) (hz : z.Fits)
    (hl : ∀ q, (L q).Fits) (hm : M.Fits) (run : s.Runs) (ok : s.Accepts ac ae L) :
    ∃ d : Stop K x z, d.Fits b.bodyA b.bodyO ∧ ∀ q,
      d.Plays (j.ob (cpx.single r q)) (M.comp (L q)) (b.paysA M.toLeg q) (b.paysO M.toLeg q) := by
  let g : Stop.Roll r V W := ⟨b.k,b.h,b.stitch,L,b.markA,b.markO⟩
  have gd : g.Good :=
    ⟨fly.stitch,hl,fun q => (fly.legs q).left,fun q => (fly.legs q).right,fun q => (fly.legs q).square⟩
  obtain ⟨_,k,plays⟩ := gd.stop hx hy run ok
  obtain ⟨d,hf,_,jump⟩ := k.play route c fly.lapA fly.lapO hy hz hm
  exact ⟨d,hf,fun q => jump _ _ _ _ (plays q) (gd.a q)⟩

end Wing

namespace Stop

variable {x : Book V} {y : Book W} {z : Book Z} {K : DGCat.{0}}

def dress (b : Stop K x y) (k : Act K V.A W.A) (M : Passport W Z)
    (g : Enh y.cat z.cat) (r : I → Brand (Enh y.cat Z.O)) (m : Brand (Enh W.A z.cat)) :
    Stop K x z where
  act := send g b.act
  plain := switchOut k m * sent g b.plain
  pin i := switchOut b.act (r i) * sent M.o (b.pin i)

variable {b : Stop K x y} {k : Act K V.A W.A} {h : Act K V.O W.O}
    {M : Passport W Z} {g : Enh y.cat z.cat} {l : Brand (Enh y.cat Z.C)}
    {r : I → Brand (Enh y.cat Z.O)} {m : Brand (Enh W.A z.cat)}

lemma Fits.dress (c : b.Fits k h) (t : M.Stanza y z g l r m) :
    (b.dress k M g r m).Fits (send M.a k) (send M.o h) where
  plain := by
    dsimp only [Stop.dress]
    have e := c.plain.sent g
    rw [send_send,send_pull] at e
    rw [send_send]
    exact (t.plain.switchOut k).trans e
  pin i := by
    dsimp only [Stop.dress]
    have e := (c.pin i).sent M.o
    rw [send_send,send_pull] at e
    rw [send_send]
    exact ((t.right i).switchOut b.act).trans e

lemma Plays.dress {q : K.Obj} {L : Passport V W} {a o}
    (p : b.Plays q L a o) (mark : Brand.Fits a (k.ob q) L.a)
    (t : M.Stanza y z g l r m) (hm : M.Fits) :
    (b.dress k M g r m).Plays q (M.comp L) (post M.a a) (post M.o o) := by
  obtain ⟨_,w⟩ := p
  have pr : post z.m (post M.a a)⁻¹ * vertex q (switchOut k m * sent g b.plain)
       = pre L.a m * post g (post y.m a⁻¹ * vertex q b.plain) := by
    rw [map_mul,vertex_switchOut,vertex_sent]
    have n := Brand.interchange t.plain mark
    rw [post_comp,post_comp] at n
    rw [map_mul,map_inv,map_inv,map_inv,eq_mul_inv_iff_mul_eq.mpr n]
    group
  have pi : (fun i => vertex q (switchOut b.act (r i) * sent M.o (b.pin i)) *
        pre (x.q i) (post M.o o)) =
      (fun i => pre (b.act.ob q) (r i) *
        post M.o (vertex q (b.pin i) * pre (x.q i) o)) := by
    funext i
    rw [map_mul,vertex_switchOut,vertex_sent,map_mul,pre_post,mul_assoc]
  dsimp only [Plays,Stop.dress]
  rw [pr,pi]
  exact ⟨_,t.comp w hm⟩

end Stop

namespace Stamp

variable {B D E K : DGCat.{0}} {r t : K.Obj} {A : Act K B D} {f : Enh B D}

lemma issue {w : Brand (Enh B D)} (h : w.Fits (A.h.obj r) f) :
    ∃ s : Stamp A r f, s.word⁻¹ = w := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨⟨i.symm⟩, ?_⟩
  dsimp only [word]
  rw [sig_symm,inv_inv]

lemma across (s : Stamp A r f) (u : r ⟶ t) :
    Across s.word⁻¹ 1 (A.h.map u) (s.pay u) := by
  have g : Across s.word 1 (s.pay u) (A.h.map u) := by
    rw [word, ← sig_refl (A.h.obj t), Brand.across, Iso.refl_hom, Category.comp_id]
    rfl
  simpa only [inv_one] using g.symm

lemma sent {g : Enh D E} {F : Enh B E}
    (s : Stamp (send g A) r F)
    {w : Brand (Enh B D)}
    (h : s.word⁻¹ = post g w)
    (u : r ⟶ t) :
    Across (post g w) 1 (postMap g (A.h.map u)) (s.pay u) := by
  rw [← h]
  exact (s.across u).adapt (send_arrow ..) .refl

end Stamp

/-- Output from a dressed passage. `a,o` are the root receipts
(after posting them along the dress). -/
structure Admission (K : DGCat.{0}) (x : Book V) (z : Book Z)
    (A : Act K V.A Z.A) (H : Act K V.O Z.O) (t : K.Obj) (P : Passport V Z)
    (a : Brand (Enh V.A Z.A)) (o : Brand (Enh V.O Z.O)) : Prop where
  plain : a.Fits (A.ob t) P.a
  pin : o.Fits (H.ob t) P.o
  offer : ∃ d : Stop K x z, d.Fits A H ∧ d.Plays t P a o

namespace Admission

variable {K : DGCat.{0}} {x : Book V} {y : Book W} {z : Book Z}
    {A : Act K V.A W.A} {H : Act K V.O W.O} {t : K.Obj}
    {P : Passport V W} {Q : Passport W Z}
    {a : Brand (Enh V.A W.A)} {o : Brand (Enh V.O W.O)}

theorem dress (m : Admission K x y A H t P a o)
    (v : Q.Fits) (hy : y.Fits) (hz : z.Fits) :
    Admission K x z (send Q.a A) (send Q.o H) t (Q.comp P) (post Q.a a) (post Q.o o) where
  plain := m.plain.post Q.a
  pin := m.pin.post Q.o
  offer := by
    obtain ⟨_,c,p⟩ := m.offer
    obtain ⟨_,_,_,_,w⟩ := v.stanza hy hz
    exact ⟨_,c.dress w,p.dress m.plain w v⟩

theorem issue (m : Admission K x y A H t P a o)
    {F l r s} (w : P.Stanza x y F l r s) :
    ∃ (d : Stop K x y) (f : Stamp A t P.a) (g : Stamp H t P.o) (h : Stamp d.act t F),
      f.word⁻¹ = a ∧ g.word⁻¹ = o ∧ d.Fits A H ∧
        Stop.Invoice (L := P) (d := d) f g h r s := by
  obtain ⟨d,c,p⟩ := m.offer
  obtain ⟨f,hf⟩ := Stamp.issue m.plain
  obtain ⟨g,hg⟩ := Stamp.issue m.pin
  rw [← hf, ← hg] at p
  obtain ⟨h,i⟩ := p.invoice w
  exact ⟨d,f,g,h,hf,hg,c,i⟩

end Admission

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
