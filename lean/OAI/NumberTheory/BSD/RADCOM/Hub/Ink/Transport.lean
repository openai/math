module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Full
public import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Signature
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Pressure.Strong
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective
import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Map

/-!
# Page transport

Strong extensions preserving spectator bounds transport assertions
forward; assertions also pass down to the hull.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ink
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W V : Coh} [W.Core] [V.Core] {X : Type 1}

section Forward
namespace Page
variable (R : Page W X) (F : Strong W V)

public def push : Page V X where
  A := R.A.image F.toMap
  law i := (F.slope (R.A.ok i)).symm ▸ R.law i
  mark x a := F.g.cut (R.mark x a)
  le x a := by rw [R.A.image_top]; exact F.g.cut_mono (R.le ..)
  top x := by rw [R.top, R.A.image_top]
  bot x := by rw [R.bot, F.g.cut_bot]
  growth x i b ε hε t ht := by
    rw [R.A.image_bun,F.pinCost (R.A.bundle x) (R.le ..) (add_nonneg ht ht)]
    exact R.growth x i b ε hε t ht

public theorem push_bun (x) : (R.push F).A.bun x = F.c.ob (R.A.bun x) :=
  R.A.image_bun ..

public theorem push_mark (x a) : (R.push F).mark x a = F.g.cut (R.mark x a) := by simp [push]

public theorem pass_push (s : F.Spect) : Pass R (R.push F) := by
  intro d
  change R.Holds d → (R.push F).Holds d
  cases d <;> simp only [Holds,push]
  case gap => exact (F.g.gap_cut (F.g.dom_all _) (R.le ..) (R.le ..)).trans
  case sup => intro h; rw [← F.g.cut_sup,h]
  case inf => intro h; rw [← F.g.cut_infT (R.le ..) (R.le ..),h]
  case map =>
    intro h
    rw [R.A.image_arr, ← F.g.cut_mapT,h]
    rw [R.A.src_arr]
    exact R.le ..
  case comap =>
    intro h
    rw [R.A.image_arr, ← F.g.cut_comapT,h]
    rw [R.A.tgt_arr]
    exact R.le ..
  case right => intro h; rw [R.A.image_top, ← F.g.cut_mul,h]
  case pressure x _ w K t _ =>
    rintro ⟨hw,h⟩
    rw [R.A.image_bun,← h]
    exact ⟨hw,F.P_fin (R.A.bundle x) ⟨w, R.mark x ∘ K⟩ t hw (fun _ => R.le ..)⟩
  case spect x y _ _ _ _ _ =>
    rw [R.A.image_host,R.A.image_host]
    exact fun h => s (R.A.bundle x) (R.A.bundle y) h

end Page
end Forward

section Down

variable {R : Page W X} {S : Page V X}

/-- Positive tests descend along a matching deep comparison. -/
theorem pass_back (p : Comparison R.A S.A) (deep : p.Deep)
    {F : W.Strong V} (v : p.Via F.toMap)
    (m : ∀ x a, p.cut x (R.mark x a) = S.mark x a) :
    Pass S R := by
  intro d
  change S.Holds d → R.Holds d
  cases d <;> simp only [Page.Holds]
  case gap => rw [← p.gap_cut (R.le ..) (R.le ..),m,m]; exact id
  case sup =>
    intro h
    apply (p.inj (sup_le (R.le ..) (R.le ..)) (R.le ..)).mp
    rw [p.sup (R.le ..) (R.le ..),m,m,m,h]
  case inf =>
    intro h
    apply (p.inj (inf_le_left.trans (R.le ..)) (R.le ..)).mp
    rw [p.inf (R.le ..) (R.le ..),m,m,m,h]
  case map =>
    intro h
    apply (p.inj (R.A.map_le ..) (R.le ..)).mp
    rw [p.map _ (R.le ..),m,m,h]
  case comap =>
    intro h
    apply (p.inj (R.A.comap_le ..) (R.le ..)).mp
    rw [p.comap _ (R.le ..),m,m,h]
  case right =>
    intro h
    apply (p.inj (R.A.mul_le (R.le ..) le_rfl) (R.le ..)).mp
    rw [p.right _ (R.le ..),m,m,h]
  case pressure x _ w K t _ =>
    rintro ⟨hw,h⟩
    refine ⟨hw,?_⟩
    rw [← deep x ⟨w, R.mark x ∘ K⟩ t hw (fun _ => R.le ..)]
    simpa only [Pens.map,Function.comp_def,m] using h
  case spect x y a _ K K' _ =>
    intro h
    have m' z b : (v.link z).cut (R.mark z b) = S.mark z b :=
      (v.link_cut (R.le ..)).trans (m ..)
    refine SpectBound.reflectLink (v.link x) (v.link y) ?_
      (fun _ => R.le ..) (fun _ => R.le ..) ?_
    · rw [v.link_src,v.link_src, ← R.A.host_mul]; exact R.le ..
    · rw [← v.link_mul]
      simpa only [Function.comp_def,m',v.link_tgt] using h

omit [W.Core] [V.Core] in
theorem deep_pin {A : W.Anchors (Letter X)} {B : V.Anchors (Letter X)}
    (p : Comparison A B) (deep : p.Deep)
    {x u} (hu : u ≤ A.top x) {t : ℝ} (ht : 0 ≤ t) :
    (V.D (B.bun x)).pinCost (p.cut x u) t t = (W.D (A.bun x)).pinCost u t t := by
  let e := (Fintype.equivFin Unit).symm
  rw [Deg.pinCost, Deg.pinCost, p.len_cut hu]
  congr 1
  rw [← Deg.P_reindex_equiv (V.D _) _ _ e, ← Deg.P_reindex_equiv (W.D _) _ _ e]
  exact deep x ((Pens.single (t+t) u).reindex e) _ (fun _ => add_nonneg ht ht) (fun _ => hu)

end Down

/-- If the colors form a hull, realize it as a full page satisfying
all assertions of the original page. -/
public theorem Page.realize [HullTheory] [ComparisonTheory] {S : Page V X}
    (h : S.A.Hull S.colors) :
    ∃ (W : Coh) (_ : W.Core) (_ : W.Dense) (_ : W.Trimmed) (R : Page W X),
      R.Full ∧ Pass S R := by
  obtain ⟨W,c,d,t,A,p,cv,onto,deep⟩ := HullTheory.hull h
  obtain ⟨F,⟨v⟩⟩ := ComparisonTheory.strong p cv deep
  choose g hg m using fun x a => onto.surj (Set.mem_range_self (f := S.mark x) a)
  let R : Page W X :=
    { A := A
      law := fun i => by
        have e := V.slope_iso (F.bundle (A.bundle (.atom i))) (v.on _) (v.isIso _)
        rw [F.slope (A.bundle _)] at e
        exact e.symm ▸ S.law i
      mark := g
      le := hg
      top x := (p.inj (hg ..) le_rfl).mp (by rw [m,S.top,p.top])
      bot x := (p.inj (hg ..) bot_le).mp (by rw [m,S.bot,p.bot])
      growth := by
        intro x i b ε hε t ht
        rw [← deep_pin p deep (hg ..) ht,m]
        exact S.growth x i b ε hε t ht }
  refine ⟨W,c,d,t,R,⟨cv,?_⟩,pass_back p deep v m⟩
  intro x u hu
  obtain ⟨a,e⟩ := onto.mem hu
  exact ⟨a,(p.inj (hg ..) hu).mp ((m ..).trans e)⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Ink
