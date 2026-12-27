module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatAssembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crossings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter P2
variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}
variable (e : Crossing W) (light : W.b.Light) (hw : W.Valid w)



namespace Crossing

/-- Marking map in precision. -/
abbrev markPrec (w : W.α → Wrd W.I) (N : W.α → ℝ) (a : Marker W.b.u) :
    (e.tray w).slotPrec N ⟶ (e.trayAt w a).slotPrec N :=
  (W.shMist N).map (e.mark w a)

include light hw

lemma cover_mark : AssemblyCover W.rays (e.mark w) :=
  (e.high_mark light hw).mono fun _ h => h.exists

lemma cover_markPrec (N : W.α → ℝ) : AssemblyCover W.rays (e.markPrec w N) :=
  (e.cover_mark light hw).push _

lemma prec_ext {N : W.α → ℝ} {p : W.T} {X : W.PrecSh N} (hx : IsPMat W.rays X)
    {f g : Sat X ((e.tray w).slotPrec N) p}
    (sq : ∀ a, f.append (e.markPrec w N a) = g.append (e.markPrec w N a)) :
    f = g :=
  (e.cover_markPrec light hw N).sat_ext hx.toIsSheaf
    ((e.blankG hw _).pmPrec N).toIsSheaf sq

omit light hw in
private lemma desc {f : Cut W.P} {N : W.α → ℝ} (nn : ∀ i, 0 ≤ N i)
    {X Y : Daylit W} {m : X ⟶ Y} {b : Y ⟶ Y} {d}
    (s : Sounding m e f d) (pb : Predicts e f N b) :
    PaidLiftAt (W.changeMist N) (e.pay f).property m (m ≫ b) d := by
  obtain ⟨a,ha⟩ := s.descends pb nn
  refine ⟨(W.changeMist N).map a,?_⟩
  rw [← Functor.map_comp,Γmap_comp,NatTrans.comp_app,← Category.assoc]
  exact ha

lemma assemble (f : Cut W.P) {N : W.α → ℝ} (nn : ∀ i, 0 ≤ N i)
    (b : ∀ a, e.atDay w a ⟶ e.atDay w a)
    (pb : ∀ a, Predicts e f N (b a))
    (nat : ∀ {a a'} (g : e.atDay w a ⟶ e.atDay w a'), b a ≫ g = g ≫ b a') :
    ∃ op : Sat ((e.tray w).slotPrec N) ((e.tray w).slotPrec N) (e.pay f).val,
      ∀ a, op.append (e.markPrec w N a) =
        (Sat.ofNat ((W.shMist N).map (e.mark w a ≫ b a))).relax (e.pay f).property := by
  have hx := ((e.blankG hw _).pmPrec N).toIsSheaf
  refine (e.cover_mark light hw).assemble_paid (X := e.day w) (W.changeMist N) (e.pay f).property hx hx
    (fun a => ((e.blankG_at hw _ a).pmPrec N).toIsSheaf)
    (fun a => e.mark w a ≫ b a) (fun a k => a.pole ≤ k.pole) ?_ ?_
  · intro a k h
    obtain ⟨g,hg⟩ := e.mark_factors w h
    exact ⟨g,hg,by rw [Category.assoc,nat,← Category.assoc,hg]⟩
  · refine (e.high_sounding light hw f).mono ?_
    intro d hd a a'
    obtain ⟨k,hk,s⟩ := Marker.exists_more hd (a+a')
    exact ⟨k,(a.left a').trans hk,(a.right a').trans hk,desc e nn s (pb k)⟩

omit light hw

lemma mark_quot (a : Marker W.b.u) :
    QSlot.IsQuotient (e.day w) [a.atCut e.x] (e.mark w a) :=
  QSlot.isQuotient_whiskerRight_π
    ((Functor.whiskeringRight _ _ _).obj W.changeArch) _ _

lemma factors_mark {Y : Daylit W} (h : Marked Y e.x) (g : e.day w ⟶ Y) :
    ∃ a k, e.mark w a ≫ k = g := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,_,(e.mark_quot a).fac_descNat g ?_⟩
  intro d p hp
  have : p = a.atCut e.x := List.mem_singleton.mp hp
  subst p
  unfold QSlot.inc
  rw [g.naturality]
  change _ ≫ QSlot.inc Y (a.atCut e.x) d = _
  rw [ha _,comp_zero]

end Crossing

variable {N : W.α → ℝ} {X : Daylit W}

abbrev PaidOp (N : W.α → ℝ) (X : Daylit W) (p : Cut W.T) :=
  Sat ((W.shMist N).obj X) ((W.shMist N).obj X) p.val

/-- Act as prescribed into any exact target with actual clocks in both axes. -/
def Performs (x y : W.I) (b : ∀ Y : Daylit W, Y ⟶ Y)
    (p : Cut W.T) (op : PaidOp N X p) : Prop :=
  ∀ {Y : Daylit W}, Sunlit Y → Watches Y x y → ∀ g : X ⟶ Y,
    ∀ d d' (h : d + p.val ≤ d'),
      op.app d d' h ≫ ((W.shMist N).map g).app d' =
        ((W.shMist N).map (g ≫ b Y)).app d ≫
          ((W.shMist N).obj Y).map
            (homOfLE ((le_add_of_nonneg_right p.property).trans h))

lemma Watches.flip {x y : W.I} (h : Watches X x y) : Watches X y x := by
  refine ⟨h.ymark,h.xmark,?_⟩
  obtain ⟨e,k,rfl,rfl⟩ := h.crossing
  exact ⟨e.rev,by rwa [e.rev_cut],rfl,rfl⟩

include light hw in
lemma Crossing.perform (f : Cut W.P) (nn : ∀ i, 0 ≤ N i)
    (b : ∀ Y : Daylit W, Y ⟶ Y)
    (pb : ∀ a, Predicts e f N (b (e.atDay w a)))
    (nat : ∀ {Y Z}, Sunlit Y → Watches Y e.x e.y → Sunlit Z → Watches Z e.x e.y →
      ∀ g : Y ⟶ Z, b Y ≫ g = g ≫ b Z) :
    ∃ op : PaidOp N (e.day w) (e.pay f), Performs e.x e.y b (e.pay f) op := by
  have sun := e.sunlit_at light hw
  have watch := e.watches_at light hw
  obtain ⟨op,hop⟩ := e.assemble light hw f nn _ pb (fun {_ _} =>
    nat (sun _) (watch _) (sun _) (watch _))
  refine ⟨op,?_⟩
  intro Y hy m g d d' h
  obtain ⟨a,k,rfl⟩ := e.factors_mark m.xmark g
  rw [Functor.map_comp,NatTrans.comp_app,← Category.assoc]
  have ok := congrArg (fun t => t.app d d' h) (hop a)
  simp only [Sat.append_app,Crossing.markPrec,Sat.relax_app,Sat.ofNat_app] at ok
  rw [ok,Category.assoc,NatTrans.naturality,← Category.assoc,
    ← NatTrans.comp_app,← Functor.map_comp,
    Category.assoc,nat (sun a) (watch a) hy m,← Category.assoc]

namespace Performs
variable {x y : W.I} {b c : ∀ Y : Daylit W, Y ⟶ Y} {p q : Cut W.T}
variable {f : PaidOp N X p} {g : PaidOp N X q}

lemma append (hf : Performs x y b p f)
    {Y : Daylit W} (hy : Sunlit Y) (m : Watches Y x y) (k : X ⟶ Y) :
    f.append ((W.shMist N).map k) =
      (Sat.ofNat ((W.shMist N).map (k ≫ b Y))).relax p.property :=
  Sat.ext (hf hy m k)

lemma flip (hf : Performs x y b p f) : Performs y x b p f :=
  fun hy m => hf hy m.flip

lemma relax (hf : Performs x y b p f) (le : p ≤ q) : Performs x y b q (f.relax le) :=
  fun hy m k d d' h => hf hy m k d d' ((add_le_add_right (show p.val ≤ q.val from le) _).trans h)

lemma comp (hf : Performs x y b p f) (hg : Performs x y c q g) :
    Performs x y (fun Y => c Y ≫ b Y) (p+q) (f.comp g) := by
  intro Y hy m k d d' h
  rw [Sat.comp_app',Category.assoc,hg hy m,← Category.assoc,hf hy m,
    Category.assoc,← Functor.map_comp,Category.assoc]
  rfl

include light hw

/-- Compare two performances across an exact arrow into a seam slot.
It is enough for the prescriptions to agree on markings of that slot. -/
lemma natural
    (hx : IsPMat W.rays X) (k : X ⟶ e.day w)
    {f' : PaidOp N (e.day w) p} (hf : Performs e.x e.y b p f)
    (hf' : Performs e.x e.y c p f') (eq : ∀ a, b (e.atDay w a) = c (e.atDay w a)) :
    f.append ((W.shMist N).map k) = f'.prepend ((W.shMist N).map k) := by
  refine e.prec_ext light hw (W.pm_shMist _ hx) fun a => Sat.ext ?_
  have hy := e.sunlit_at light hw a
  have m := e.watches_at light hw a
  intro d d' h
  rw [Sat.append_app,Sat.append_app,Sat.append_app,Sat.prepend_app,Crossing.markPrec,
    Category.assoc,← NatTrans.comp_app,← Functor.map_comp,hf hy m,eq a,Category.assoc,
    Functor.map_comp,NatTrans.comp_app,Category.assoc,Category.assoc,hf' hy m]

lemma mark {op : PaidOp N (e.day w) p} (h : Performs e.x e.y b p op) (a : Marker W.b.u) :
    op.append (e.markPrec w N a) =
      (Sat.ofNat ((W.shMist N).map (e.mark w a ≫ b _))).relax p.property :=
  h.append (e.sunlit_at light hw a) (e.watches_at light hw a) _

lemma eq {op op' : PaidOp N (e.day w) p}
    (h : Performs e.x e.y b p op) (h' : Performs e.x e.y c p op')
    (eq : ∀ a, b (e.atDay w a) = c (e.atDay w a)) : op = op' := by
  refine e.prec_ext light hw ((e.blankG hw _).pmPrec N) fun a => ?_
  rw [h.mark e light hw,h'.mark e light hw,eq]

omit light hw

lemma of_nat (x y : W.I) (p : Cut W.T)
    (nat : ∀ {Y : Daylit W}, Sunlit Y → Watches Y x y →
      ∀ k : X ⟶ Y, b X ≫ k = k ≫ b Y) :
    Performs x y b p ((Sat.ofNat ((W.shMist N).map (b X))).relax p.property) := by
  intro Y hy m k d d' h
  rw [Sat.relax_app, Sat.ofNat_app, Category.assoc,NatTrans.naturality,
    ← Category.assoc,← NatTrans.comp_app,← Functor.map_comp,nat hy m]

lemma id (x y : W.I) (X : Daylit W) (p : Cut W.T) :
    Performs x y (fun Y => 𝟙 Y) p ((Sat.id ((W.shMist N).obj X)).relax p.property) := by
  intro Y hy m k d d' h
  rw [Sat.relax_app,Sat.id_app,NatTrans.naturality,Category.comp_id]

end Performs
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
