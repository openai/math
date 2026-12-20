module
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Provider
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Lift
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Amp
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Build
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Chart
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Route
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ

/-!
# Column displays on unary and pair words

For the pair, split the spectator into two unary spectators.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Realize.Pad
open Sheet Diag Coh C11 C11.Ferry Finset Ob Arr
universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {L : Joint U V D} {G : QGroup} {Φ : CoreAction W G} {M : Rig F L Φ}

variable (p : Pad G F L PProbe) (r : Realize G F L PProbe)
  (X : D.G.Ob) {I : Type} [Fintype I]

abbrev Root (p : Pad G F L PProbe) (I : Type) [Fintype I] := p.base.word I

private abbrev two (I : Type) := Equiv.refl (I ⊕ I)

def pairWord (m : I ⊕ I → WaveMode G ι PProbe) : D.C.Ob :=
  D.transport (p.word r X m) (p.base.wordSplit (two I) * (X.word (I ⊕ I)).id)

def pairColumn (m : I ⊕ I → WaveMode G ι PProbe) (A : (X.word (I ⊕ I)).Col) : D.C.Ob :=
  D.amp (A.tensorLeft (p.Root I * p.Root I)) (p.pairWord r X m)

abbrev ink (m : I → WaveMode G ι PProbe) (A : (X.word I).Col) : Pack F L :=
  p.power I * r.ampPack A m

abbrev pairInk (m : I ⊕ I → WaveMode G ι PProbe)
    (A : (X.word (I ⊕ I)).Col) : Pack F L :=
  (p.power I * p.power I) * r.ampPack A m

namespace Works

variable {p r X}
variable [FreeUl U] [Pack.Theory.{u}] {β : Beta} {w : Plane β X}
variable (h : p.Works r M X (fun i _ _ _ => (w.chart i).Reg))
  (hr : r.Final w.words PProbe.translate)

omit [FreeUl U] [Pack.Theory.{u}] [D.Here] in
include h in
theorem rank_root : (p.Root I).rk = 1 := by
  unfold Root Ob.word Finset.ten
  induction (univ (α := I)).toList with
  | nil => exact rk_one
  | cons i l ih => rw [List.map_cons, List.prod_cons, rk_mul, h.rank, ih, mul_one]

include h hr

private theorem pairIso (m : I ⊕ I → WaveMode G ι PProbe) :
    D.Isom (p.word r X m) (p.pairWord r X m)
      (p.base.wordSplit (two I) * (X.word (I ⊕ I)).id) :=
  (h.form_word hr.valid m).transport_isom
    ((p.base.wordSplit_on _).mul (show (X.word (I ⊕ I)).id :ₒ _ ⟶ _ from ⟨rfl,rfl⟩)).src
    ((p.base.wordSplit_iso _).mul (iso_id _))

private theorem pairForm (m : I ⊕ I → WaveMode G ι PProbe) :
    D.Form (p.pairWord r X m) ((p.Root I * p.Root I) * X.word (I ⊕ I)) :=
  (h.pairIso hr m).form_right
    ((p.base.wordSplit_on _).mul (show (X.word (I ⊕ I)).id :ₒ _ ⟶ _ from ⟨rfl,rfl⟩)).tgt

omit h hr [FreeUl U] [Pack.Theory.{u}] [UPTheory] [D.Here] in
private theorem cancel {A B C : D.C.Ob} {f g k : D.G.Arr}
    (hf : D.Isom A B f) (hg : D.Isom A C g) (m : k.src = f.tgt) (e : k ⊚ f = g) :
    D.Isom B C k := by
  have := hg.comp hf.inv
  rwₒ [← e, comp_assoc, hf.iso.comp_inv, comp_id] at this
  exact this

private theorem pairProduct (m : I ⊕ I → WaveMode G ι PProbe) :
    D.Isom (p.pairWord r X m)
      (p.word r X (m ∘ Sum.inl) * p.word r X (m ∘ Sum.inr))
      ((p.Root I).interchange (p.Root I) (X.word I) (X.word I) ⊚
        (p.Root I * p.Root I).id * X.wordSplit (two I)) := by
  refine cancel ((h.pairIso hr m).comp (h.isom_word hr.valid m))
    (((h.isom_word hr.valid _).mul (h.isom_word hr.valid _)).comp
      ((h.valid hr.valid).wordObj_split m (two I))) ?_ ?_
  · unfold Root wordSplit Ob.word
    wt
  · unfold Root wordSplit Ob.word
    rwₒ [comp_assoc, ← comp_assoc (_ * _), ← comp_mul_comp, id_comp, comp_id,
      ← unzipTen_splitTen, ← comp_assoc, interchange_interchange, id_comp]

theorem pairs (m : I ⊕ I → WaveMode G ι PProbe) :
    Pairs (p.Root I) (p.Root I) (X.wordBox (.refl (I ⊕ I)))
      (p.column r (m ∘ Sum.inl)) (p.column r (m ∘ Sum.inr))
      (p.pairColumn r X m) :=
  fun _ _ _ _ =>
    Form.amp_left_box (X.wordSplit_on (two I)) (X.wordSplit_iso _)
      (h.form_word hr.valid _) (h.form_word hr.valid _) (h.pairForm hr m)
      (h.pairProduct hr m) _ _

omit h in
theorem packPairs (m : I ⊕ I → WaveMode G ι PProbe) :
    PackPairs (p.Root I) (p.Root I) (X.wordBox (.refl (I ⊕ I)))
      (p.ink r X (m ∘ Sum.inl)) (p.ink r X (m ∘ Sum.inr))
      (p.pairInk r X m) := by
  intro A B _ _
  have e := Pack.Same.mul (.refl (p.power I * p.power I))
    (hr.valid.ampPack_split m (two I) A B)
  have s := Pack.Isom.interchange_padded (p.base_power (I := I)) (p.base_power (I := I))
    (hr.valid.ampPack_base (m ∘ Sum.inl) A) (hr.valid.ampPack_base (m ∘ Sum.inr) B)
  have k := s.comp e.isom
  rwa [comp_id (s.on.src.trans e.base.symm)] at k

variable [DecidableEq I] [Nonempty I]
  [ChartTheory] (hw : w.words.Law)
include hw

private theorem displays (m : I → WaveMode G ι PProbe) {P : Pack F L} {S : D.G.Ob}
    (rk : S.rk = 1) (f : D.Form P.tgt S)
    {g} (hg : g :ₒ p.Root I ⟶ S) (e : D.Isom (p.power I).tgt P.tgt g)
    {A} (ha : D.Isom (p.word r X m) A (g * (X.word I).id))
    {q} (hq : WaveCfg.probes U PProbe.translate m = q) :
    let c := w.words.chart q
    let d := fun a : (X.word I).Col => D.amp (a.tensorLeft S) A
    Display S c d ∧
      ((∀ i, (m i).IsH) → Packed S c d (fun a => P * r.ampPack a m)) := by
  subst q
  intro c d
  have hc : c.Law := hw.law _
  have fa : D.Form A (S * X.word I) := ha.form_right (by wt)
  have transfer {a x} (hx : c.Reg a x) :
      D.Reg (d a) (S.full * x) ∧ D.deg (d a) (S.full * x) = c.deg a x := by
    have hs := h.shadow m a
    have u := (h.form_word hr.valid m).amp_left_change fa hg ha a
    have eg : g.map (p.Root I).full = S.full := by
      rw [← hg.src, ← hg.tgt]
      exact e.iso.epi.im
    have ex : (g * a.total.id).map ((p.Root I).full * x) = S.full * x := by
      rw [Arr.map_mul_id (by rw [hg.src]) (hc.le hx), eg]
    rw [← ex]
    exact ⟨u.reg_map (hs.right hx), (u.deg_map (hs.right hx)).trans
      ((hs.deg hx).trans (hr.agrees.eq a m hx).symm)⟩
  have disp : Display S c d :=
    Display.build hc rk (fun _ => fa.amp _) (fun hx => (transfer hx).1)
      (fun hx => (transfer hx).2) (fun _ _ => fa.amp_left_plus ..)
  refine ⟨disp,fun hm => Packed.build disp ?_ ?_ ?_⟩
  · intro a _
    rw [Pack.tgt_mul, hr.valid.ampPack_tgt a hm]
    rw [p.word_of_isH hr.valid hm] at ha
    have eq := ha.tgt_unique (e.mul (hr.valid.form_word m).isom_id)
    unfold d
    rw [eq]
    exact ((hr.valid.form_word m).amp_tensorLeft f a).symm
  · intro a x hx
    rw [show S = P.base from f.eta.symm]
    exact P.wit_full.mul (hr.agrees.wit a m hm hx)
  · intro a b _ _
    have e₁ := Pack.Same.mul (.refl P) (hr.valid.ampPack_plus m a b)
    have e₂ := Pack.Isom.mulPlus P (r.ampPack a m) (r.ampPack b m)
    rw [show P.base = S from f.eta, hr.valid.ampPack_base m a, hr.valid.ampPack_base m b] at e₂
    have := e₂.comp e₁.isom
    rwa [comp_id (e₂.on.src.trans e₁.base.symm)] at this

theorem display (m : I → WaveMode G ι PProbe)
    {q} (hq : WaveCfg.probes U PProbe.translate m = q) :
    Display (p.Root I) (w.words.chart q) (p.column r m) ∧
      ((∀ i, (m i).IsH) → Packed (p.Root I) (w.words.chart q) (p.column r m) (p.ink r X m)) :=
  h.displays hr hw m h.rank_root (p.form_power I) ⟨rfl,rfl⟩ (p.form_power I).isom_id
    (by rw [← Ob.id_mul]; exact (h.form_word hr.valid m).isom_id) hq

theorem pair_display (m : I ⊕ I → WaveMode G ι PProbe)
    {q} (hq : WaveCfg.probes U PProbe.translate m = q) :
    Display (p.Root I * p.Root I) (w.words.chart q) (p.pairColumn r X m) ∧
      ((∀ i, (m i).IsH) → Packed (p.Root I * p.Root I) (w.words.chart q)
        (p.pairColumn r X m) (p.pairInk r X m)) := by
  refine h.displays hr hw m (by rw [rk_mul, h.rank_root, mul_one])
    ((p.form_power I).mul (p.form_power I))
    (p.base.wordSplit_on (two I)) ?_ (h.pairIso hr m) hq
  simp only [Pack.tgt_mul, power, Pack.tgt_ten]
  exact D.isom_splitTen (fun _ => p.form) (two I)

end Works
end OAI.NumberTheory.BSD.RADCOM.Realize.Pad
