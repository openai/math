module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Plain
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# The four coherence moves through a break
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}

inductive Form (I : Type)
  | nil
  | leaf (i : I)
  | join (a b : Form I)

inductive Turn (I : Type)
  | l (i : I)
  | r (i : I)
  | b (i j : I)
  | a (i j k : I)

variable {I : Type}

namespace Form

def eval {X : Type} (e : X) (t : X → X → X) (x : I → X) : Form I → X
  | nil => e
  | leaf i => x i
  | join a b => t (eval e t x a) (eval e t x b)

-- aliases tree first parameter
abbrev port (s : Form I) (p : I → D.C) :=
  s.eval (tUnit D.C) (· ⊗ₒ ·) p

abbrev arrow (s : Form I) (A : Site O) :=
  fun x => s.eval A.e (fun a b => A.t a b) x

abbrev play (s : Form I) (M : Dock D) :=
  fun x => s.eval M.u (fun a b => M.t a b) x

def zip (p q : I → D.C) :
    (s : Form I) → IsoA (s.port (fun i => p i ⊗ₒ q i)) (s.port p ⊗ₒ s.port q)
  | nil => (tRUnit (tUnit D.C)).symm
  | leaf _ => IsoA.refl _
  | join a b =>
    ((zip p q a).tensor (zip p q b)).trans
      (align (a.port p) (a.port q) (b.port p) (b.port q))

lemma mul (s : Form I) (x y : I → A.R) :
    s.arrow A x * s.arrow A y = s.arrow A (x * y) := by
  induction s with
  | nil => exact A.idem A.obj_e
  | leaf => rfl
  | join a b ha hb =>
    exact (A.tt (a.arrow A x) (b.arrow A x) (a.arrow A y) (b.arrow A y)).trans
      (congrArg₂ (fun u v => A.t u v) ha hb)

lemma runBox (s : Form I) {p q r : I → D.C}
    (x : ∀ i, Out M (p i ⊗ₒ r i)) (y : ∀ i, In (q i ⊗ₒ r i)) :
    ∃ (u : Out M (s.port (fun i => p i ⊗ₒ r i)))
      (v : In (s.port (fun i => q i ⊗ₒ r i))),
    u.val = s.play M (fun i => (x i).val) ∧
    v.val = s.arrow A (fun i => (y i).val) ∧
    s.play (extend M) (fun i => box (x i) (y i)) =
      box (post (s.zip p r).hom u) (pre (s.zip q r).inv v) := by
  induction s with
  | nil =>
    let u : Out M (tUnit D.C) := ⟨M.u, show M.act (peb _) _ = _ by rw [peb,D.unit,M.eu]⟩
    let v : In (tUnit D.C) :=
      ⟨A.e, show _ * peb _ = _ by rw [peb,D.unit,A.idem A.obj_e]⟩
    exact ⟨u,v,rfl,rfl,plain_flat u v⟩
  | leaf i =>
    refine ⟨x i,y i,rfl,rfl,?_⟩
    change box _ _ = box (post (aid _) (x i)) (pre (aid _) (y i))
    rw [post_id,pre_id]
  | join a b ha hb =>
    obtain ⟨u,v,hu,hv,he⟩ := ha
    obtain ⟨w,z,hw,hz,hg⟩ := hb
    refine ⟨side u w, pair v z,
      congrArg₂ (fun a b => M.t a b) hu hw,
      congrArg₂ (fun a b => A.t a b) hv hz,?_⟩
    change weave (a.play (extend M) _) (b.play (extend M) _) = _
    rw [he,hg,weave_box,side_post,pair_pre,post_post,pre_pre]
    rfl

end Form

namespace Turn

def src : Turn I → Form I
  | l i => .join .nil (.leaf i)
  | r i => .join (.leaf i) .nil
  | b i j => .join (.leaf i) (.leaf j)
  | a i j k => .join (.join (.leaf i) (.leaf j)) (.leaf k)

def tgt : Turn I → Form I
  | l i => .leaf i
  | r i => .leaf i
  | b i j => .join (.leaf j) (.leaf i)
  | a i j k => .join (.leaf i) (.join (.leaf j) (.leaf k))

def wire (g : Turn I) (p : I → D.C) : IsoA (g.src.port p) (g.tgt.port p) :=
  match g with
  | l i => tLUnit (p i)
  | r i => tRUnit (p i)
  | b i j => tBraid (p i) (p j)
  | a i j k => tAssoc (p i) (p j) (p k)

lemma zipPost (g : Turn I) (p r : I → D.C) :
    (g.src.zip p r).hom ≫ₐ
      ((g.wire p).hom ▷ₐ _) ≫ₐ (_ ◁ₐ (g.wire r).hom) =
    (g.wire (fun i => p i ⊗ₒ r i)).hom ≫ₐ (g.tgt.zip p r).hom := by
  cases g <;>
    dsimp only [wire,src,tgt,Form.zip,Form.port,Form.eval,align] <;>
    strings

lemma zipPre (g : Turn I) (q r : I → D.C) :
    ((g.wire q).inv ▷ₐ _) ≫ₐ (g.src.zip q r).inv =
    (_ ◁ₐ (g.wire r).hom) ≫ₐ (g.tgt.zip q r).inv ≫ₐ
      (g.wire (fun i => q i ⊗ₒ r i)).inv := by
  cases g <;>
    dsimp only [wire,src,tgt,Form.zip,Form.port,Form.eval,align] <;>
    strings

def go (g : Turn I) (A : Site O) (p : I → A.R) : A.R :=
  match g with
  | l i => A.L (p i)
  | r i => A.Rho (p i)
  | b i j => A.B (p i) (p j)
  | a i j k => A.A (p i) (p j) (p k)

def undo (g : Turn I) (A : Site O) (p : I → A.R) : A.R :=
  match g with
  | l i => A.Linv (p i)
  | r i => A.Rinv (p i)
  | b i j => A.B (p j) (p i)
  | a i j k => A.Ainv (p i) (p j) (p k)

lemma val_hom (g : Turn I) (p : I → D.C) :
    D.val (g.wire p).hom = g.go A (fun i => peb (p i)) := by
  cases g with
  | l => exact D.val_L ..
  | r => exact D.val_Rho ..
  | b => exact D.val_B ..
  | a => exact D.val_A ..

lemma val_inv (g : Turn I) (p : I → D.C) :
    D.val (g.wire p).inv = g.undo A (fun i => peb (p i)) := by
  cases g with
  | l => exact D.val_Linv ..
  | r => exact D.val_Rinv ..
  | b i j =>
    change D.val (tBraid (p i) (p j)).inv = _
    rw [show (tBraid (p i) (p j)).inv = (tBraid _ _).hom by strings,D.val_B]
    rfl
  | a => exact D.val_Ainv ..

private lemma reindex {X Y Z : Type} [Mul X] [Mul Y] [Mul Z] {F G a b : Y → Z}
    (h : Between F G a b) (u : X → Y) (m : ∀ x y, u (x*y) = u x * u y) :
    Between (F ∘ u) (G ∘ u) (a ∘ u) (b ∘ u) := by
  constructor
  all_goals intro x y; simp only [Function.comp_apply,m]
  · exact h.fr ..
  · exact h.fl ..
  · exact h.gr ..
  · exact h.gl ..
  · exact h.fg ..
  · exact h.gf ..

lemma between (g : Turn I) (A : Site O) :
    Between (g.src.arrow A) (g.tgt.arrow A) (g.go A) (g.undo A) := by
  cases g with
  | l i => exact reindex A.left (fun p : I → A.R => p i) (fun _ _ => rfl)
  | r i => exact reindex A.right (fun p : I → A.R => p i) (fun _ _ => rfl)
  | b i j => exact reindex A.braid (fun p : I → A.R => (p i,p j)) (fun _ _ => rfl)
  | a i j k => exact reindex A.assoc (fun p : I → A.R => (p i,p j,p k)) (fun _ _ => rfl)

lemma square (g : Turn I) (x y z : I → A.R)
    (h : ∀ i, x i * y i = y i) (k : ∀ i, y i * z i = y i) :
    g.go A x * g.src.arrow A y * g.undo A z = g.tgt.arrow A y := by
  rw [(g.between A).fr,(g.between A).fg,
    show x*y=y from funext h,show y*z=y from funext k]

/-- Coherence transport. `f` accounts for the action of coherence at
the other ("past") sites. The hypothesis is the old coupon coherence;
`c` supports the new outputs. -/
theorem transport (g : Turn I) {p q r : I → D.C}
    (x : ∀ i, Out M (p i ⊗ₒ r i)) (y : ∀ i, In (q i ⊗ₒ r i))
    (f : Away M) (c : I → A.R)
    (h : f.val (M.act (g.go A (fun i => peb (p i ⊗ₒ r i)))
        (g.src.play M (fun i => (x i).val))) =
      g.tgt.play M (fun i => (x i).val))
    (hy : ∀ i, c i * (y i).val = (y i).val) :
    far f (finish (g.go A c)
      (plug (twin D (g.go A (fun i => peb (p i))) (g.undo A (fun i => peb (q i))))
        (g.src.play (extend M) (fun i => box (x i) (y i))))) =
      g.tgt.play (extend M) (fun i => box (x i) (y i)) := by
  obtain ⟨u,v,hu,hv,e⟩ := g.src.runBox x y
  obtain ⟨w,z,hw,hz,k⟩ := g.tgt.runBox x y
  have ex : post (g.wire (fun i => p i ⊗ₒ r i)).hom (near f u) = w :=
    Subtype.ext (by rw [← near_post, near_val,post_val,val_hom,hu,hw,h])
  have ey : pre (g.wire (fun i => q i ⊗ₒ r i)).inv (after (g.go A c) v) = z :=
    Subtype.ext (by
      rw [pre_val,val_inv,after_val,hv,hz]
      exact g.square _ _ _ hy (fun i => starts (y i)))
  rw [e,k,← val_hom,← val_inv,plug_twin_box,finish_box,far_box]
  apply shift (g.wire r).hom
  · rw [near_post,near_post,post_post,post_post,zipPost,← post_post,ex]
  · rw [after_pre,after_pre,pre_pre,zipPre,
      ← pre_pre,← pre_pre _ (g.wire _).inv,ey]
