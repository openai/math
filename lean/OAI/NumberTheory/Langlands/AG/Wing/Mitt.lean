module

public import OAI.NumberTheory.Langlands.AG.ELine.Line
public import OAI.NumberTheory.Langlands.AG.Gr.Ac.GD
public import OAI.NumberTheory.Langlands.AG.QC.Sec
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-! # Gloved points and linearizations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open CategoryTheory Space QC

variable {k : Type} [CommRing k] {W X Y Z G : Space k}

/-- A point of a space with line, valued in another space with line,
matching up the two lines. -/
structure Glove (L : Line X) (M : Line Y) where
  point : X ⟶ Y
  fit : (pull point).obj M.sheaf ≅ L.sheaf

variable {K : Line W} {L : Line X} {M : Line Y} {N : Line Z}
  {A : CommAlgCat.{0} k}

namespace Glove

/-- Composite (diagrammatic). -/
def comp (x : Glove L M) (y : Glove M N) : Glove L N :=
  ⟨x.point ≫ y.point, (pull x.point).mapIso y.fit ≪≫ x.fit⟩

lemma assoc (w : Glove K L) (x : Glove L M) (y : Glove M N) :
    (w.comp x).comp y = w.comp (x.comp y) := rfl

def pullback (f : X ⟶ Y) (M : Line Y) : Glove (M.pull f) M := ⟨f, .refl _⟩

def id (L : Line X) : Glove L L := pullback (𝟙 _) L

/-- Pull a section. -/
def read (x : Glove L M) (s : M.sheaf.Sec) : L.sheaf.Sec :=
  (s.pull x.point).map x.fit.hom

lemma read_comp (x : Glove L M) (y : Glove M N) (s : N.sheaf.Sec) :
    (x.comp y).read s = x.read (y.read s) := rfl

def over (x : Glove L M) (a : X A) (b : Y A) (e : x.point.app a = b) :
    L.sheaf.obj a →ₗ[A] M.sheaf.obj b :=
  e ▸ x.fit.inv.appL a

lemma over_bij (x : Glove L M) (a : X A) (b : Y A) (e : x.point.app a = b) :
    Function.Bijective (x.over a b e) := by
  subst b
  exact x.fit.inv.app_bijective _

lemma over_congr {x y : Glove L M} (e : x = y) (a : X A) (b : Y A)
    (p : x.point.app a = b) (q : y.point.app a = b) :
    x.over a b p = y.over a b q := by subst y; rfl

lemma over_comp (x : Glove L M) (y : Glove M N)
    (a : X A) (b : Y A) (c : Z A)
    (p : x.point.app a = b) (q : y.point.app b = c) (r : (x.comp y).point.app a = c)
    (v : L.sheaf.obj a) :
    (x.comp y).over a c r v = y.over b c q (x.over a b p v) := by
  subst b
  subst c
  rfl

end Glove

def gid (X G : Space k) [Gr G] : X ⟶ G :=
  ⟨fun _ => 1, fun _ _ => (Gr.base_one ..).symm⟩

def times [Gr G] (g h : X ⟶ G) : X ⟶ G :=
  ⟨fun x => g.app x * h.app x, by intros; simp [Gr.base_mul]⟩

open Space.prod (fst snd)

/-- Candidate action with linearization. -/
structure Mitt (G : Space k) (L : Line X) where
  universal : Glove (L.pull (snd : G ×ₛ X ⟶ X)) L

namespace Mitt

variable (m : Mitt G L)

def pair (g : Y ⟶ G) (x : Glove M L) :
    Glove M (L.pull (snd : G ×ₛ X ⟶ X)) :=
  ⟨Space.prod.lift g x.point, x.fit⟩

def play (g : Y ⟶ G) (x : Glove M L) : Glove M L :=
  (pair g x).comp m.universal

lemma play_comp (w : Glove K M) (g : Y ⟶ G) (x : Glove M L) :
    w.comp (m.play g x) = m.play (w.point ≫ g) (w.comp x) := rfl

/-- Source point on the composition space. -/
def start (G : Space k) (L : Line X) :=
  Glove.pullback (snd ≫ snd : G ×ₛ (G ×ₛ X) ⟶ X) L

variable [Gr G]

structure Law (m : Mitt G L) : Prop where
  one : m.play (gid X G) (.id L) = .id L
  mul : m.play (times fst (snd ≫ fst)) (start G L) =
    m.play fst (m.play (snd ≫ fst) (start G L))

namespace Law

variable {m} (h : Law m)
include h

lemma at_one (x : Glove M L) :
    m.play (gid Y G) x = x := congrArg x.comp h.one

lemma at_mul (g g' : Y ⟶ G) (x : Glove M L) :
    m.play (times g g') x = m.play g (m.play g' x) :=
  congrArg (pair g (pair g' x)).comp h.mul

def ac : Gr.Ac G X where
  act g x := m.universal.point.app (g, x)
  one_act x := congrArg (fun b => b.point.app x) h.one
  mul_act g g' x := congrArg (fun b => b.point.app (g, g', x)) h.mul
  natural f g x := (m.universal.point.naturality f (g, x)).symm

lemma hit {x y : X A} {a} (i : h.ac.gd.Edge a x y) :
    m.universal.point.app (a.1, x) = y := by
  rw [← i.src]; exact i.tgt

def sheaf : EQC h.ac.gd where
  val := L.sheaf
  act {A x y a} i := m.universal.over (a.1, x) y (h.hit i)
  act_bij i := Glove.over_bij ..
  act_act := by
    rintro A x y z a b c i j k rfl v
    have ey := h.hit i
    have ez := h.hit j
    subst z y
    exact LinearMap.congr_fun
      (Glove.over_congr h.mul.symm (b.1, a.1, x) _ rfl (h.hit k)) v
  map_act := by
    rintro A B x y u v a b f ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ _ _ rfl w
    exact (m.universal.fit.inv.naturality f rfl w).symm

def eline : ELine h.ac.gd := ⟨h.sheaf, L.isLine⟩

end Law
end Mitt

lemma Glove.ext_over {x y : Glove L M} (e : x.point = y.point)
    (w : ∀ ⦃A⦄ (a : X A) (b : Y A) (p : x.point.app a = b) (q : y.point.app a = b),
      x.over a b p = y.over a b q) : x = y := by
  obtain ⟨x, f⟩ := x
  obtain ⟨y, g⟩ := y
  obtain rfl : x = y := e
  have h : f.symm = g.symm := Iso.ext (QC.hom_ext fun _ a v =>
    LinearMap.congr_fun (w a _ rfl rfl) v)
  have : f = g := congrArg Iso.symm h
  rw [this]

/-- Arrow-side map to target. -/
def ahead {H : GD X} (P : EQC H) :
    (pull H.src).obj P.val ⟶ (pull H.tgt).obj P.val where
  app a := P.act (a := a) ⟨rfl, rfl⟩
  app_add _ := map_add _
  app_smul _ := map_smul _
  naturality φ h v := (P.map_act φ _ _ _ _ h v).symm

instance {H : GD X} (P : EQC H) : IsIso (ahead P) :=
  QC.isIso_of_app_bijective _ fun _ a => P.act_bij (a := a) ⟨rfl, rfl⟩

namespace Mitt

variable [Gr G] {a : Gr.Ac G X} (E : ELine a.gd)

def fromLine : Mitt G E.val :=
  ⟨a.mor, (asIso (ahead E.sheaf)).symm⟩

lemma play_over (g : Y ⟶ G) (x : Glove M E.val)
    (y : Y A) (b : X A) (w : ((fromLine E).play g x).point.app y = b)
    (v : M.sheaf.obj y) :
    ((fromLine E).play g x).over y b w v =
      E.sheaf.act (a := (g.app y, x.point.app y)) ⟨rfl, w⟩ (x.over y _ rfl v) := by
  subst b; rfl

lemma lawful : Law (fromLine E) where
  one := by
    refine Glove.ext_over (Space.hom_ext fun _ x => a.one_act x) ?_
    intro A x y p q
    obtain rfl : x = y := q
    apply LinearMap.ext
    intro v
    rw [play_over]
    exact E.sheaf.act_id _
  mul := by
    refine Glove.ext_over (Space.hom_ext fun _ x => a.mul_act ..) ?_
    intro A x y p q
    apply LinearMap.ext
    intro v
    rw [play_over, play_over, play_over]
    symm
    refine E.sheaf.act_act _ _ _ ?_ _
    rfl

end Mitt
end OAI.NumberTheory.Langlands.AG.Wing
