module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Head
public import OAI.NumberTheory.EllipticRank.Engine.EntailLinear

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

/-- Solution pullback under a substitution realized by a morphism. -/
lemma sol_pull (g k : File p) (l : Line R) (m : Line T)
    (f : on h X R ⟶ₕ on h X T)
    (q : Claim letters → Claim letters)
    (mem : ∀ {c}, c ∈ k.val ↔ ∃ b ∈ g.val, q b = c)
    (map : ∀ c : Safe p, c.val ∈ g.val →
      ∃ x : Sigil p (carrier c), ∃ d,
        see (cr c.val) d x.val = q c.val ∧
        scan l x = (scan m (parse c)).comp f) :
    sol l k = f.preimage (sol m g) := by
  ext a
  rw [Hom.mem_preimage,mem_sol,mem_sol]
  constructor
  · intro h c s
    obtain ⟨x,d,e,r⟩ := map c s
    have t := mem.mpr ⟨_,s,rfl⟩
    have z := h ⟨_,k.prop.2 _ t⟩ t
    rw [mem_test _ _ _ x e,r,Hom.comp_apply] at z
    exact Hom.mem_preimage.mpr z
  · rintro h ⟨b,_⟩ s
    obtain ⟨j,t,e⟩ := mem.mp s
    change _ = b at e
    subst b
    let c : Safe p := ⟨j,g.prop.2 _ t⟩
    obtain ⟨x,d,e,r⟩ := map c t
    rw [mem_test _ _ _ x e,r,Hom.comp_apply]
    exact Hom.mem_preimage.mp (h c t)

/-- Offset shift (semantically irrelevant here). -/
def shift {d} (hd : D.Mod d) (g : File p) : File p := ⟨_,g.prop.shift hd⟩

lemma sol_shift {d} (hd : D.Mod d) (g : File p) (l : Line R) :
    sol l (shift hd g) = sol l g := by
  rw [sol_pull g _ l l (Hom.id _) (fun c => c.shift d) (fun {_} => g.val.mem_shift d)]
  · ext; rw [Hom.mem_preimage,Hom.id_apply]
  intro c _
  refine ⟨parse c,c.val.offset+d,?_,(Hom.comp_id _).symm⟩
  rw [←shift_see,parsed]

lemma price_shift {d} (hd : D.Mod d) (g : File p) :
    price (shift hd g) = price g :=
  le_antisymm (price_le (fun l => (sol_shift hd g l).ge))
    (price_le (fun l => (sol_shift hd g l).le))

variable {u v : Op letters}

/-- Apply stable operation to expression. -/
def act (s : Stable (budget p) u) (x : Sigil p A) : Sigil p A :=
  ⟨_,s x.prop⟩

/-- Apply stable operation in guard. -/
def load (s : Stable (budget p) u) (g : File p) : File p :=
  ⟨_,s.load g.prop⟩

lemma sol_load (s : Stable (budget p) u) (g : File p) (l : Line R) (m : Line T)
    (f : Arr R T)
    (e : ∀ c : Safe p, c.val ∈ g.val →
      scan l (act s (parse c)) = (scan m (parse c)).comp (run h X f)) :
    sol l (load s g) = (run h X f).preimage (sol m g) :=
  sol_pull _ _ _ _ _ _ u.mem_load fun c i => ⟨_,c.val.offset,
    by unfold act; dsimp; rw [←Op.run_see,parsed],e c i⟩

/-- Row transformer. -/
def RowsMap (s : Stable (budget p) u) :=
  ∀ ⦃R : Wire D⦄ (l : Line R), ∃ (m : Line R) (f : Arr R R),
    ∀ {A} (x : Sigil p A), scan l (act s x) = (scan m x).comp (run h X f)

/-- Row transformer on a fixed rack (allows adding rows). -/
def Spread (s : Stable (budget p) u) :=
  ∀ ⦃R : Wire D⦄ (l : Line R) (t : Rack D), ∃ f : Arr R (span t),
    ∀ {A} (x : Sigil p A), keysOf x ≤ t →
      scan l (act s x) = (scan (line t) x).comp (run h X f)

variable {s : Stable (budget p) u} {t : Stable (budget p) v}

lemma RowsMap.spread (σ : RowsMap s) : Spread s := by
  intro _ l t
  obtain ⟨m,f,e⟩ := σ l
  refine ⟨(insertAll t m).comp f,fun x i => ?_⟩
  rw [run_comp,e,scan_insert m x i,Hom.comp_assoc]

lemma RowsMap.mul (σ : RowsMap s) (τ : RowsMap t) : RowsMap (s.mul t) := by
  intro _ l
  obtain ⟨m,f,e⟩ := σ l
  obtain ⟨n,k,e'⟩ := τ m
  refine ⟨n,k.comp f,fun x => ?_⟩
  have q : act (s.mul t) x = act s (act t x) := Subtype.ext (Op.mul_act ..)
  rw [q,run_comp,e,e',Hom.comp_assoc]

lemma Spread.zero : Spread (p := p) Stable.zero := by
  intro _ l t
  refine ⟨0,fun x _ => ?_⟩
  rw [show act Stable.zero x = empty p _ from Subtype.ext (Op.zero_act ..),scan_empty,run_zero]
  ext; simp

lemma Spread.one : Spread (p := p) Stable.one := by
  intro _ l t
  refine ⟨insertAll t l,fun x i => ?_⟩
  rw [show act Stable.one x = x from Subtype.ext (Op.one_act ..)]
  exact scan_insert l x i

/-- To realize the difference operation we use a common rack; the realizing map is the
difference. -/
lemma Spread.sub (σ : Spread s) (τ : Spread t) : Spread (s.sub t) := by
  intro _ l a
  obtain ⟨f,e⟩ := σ l a
  obtain ⟨k,e'⟩ := τ l a
  refine ⟨f-k,fun x i => ?_⟩
  have q : act (s.sub t) x = less (act s x) (act t x) := Subtype.ext (Op.sub_act ..)
  rw [q,scan_less,e x i,e' x i,run_sub]
  ext; simp

lemma Spread.of_eq (σ : Spread s) (e : u = v) : Spread t := by subst v; exact σ

lemma Spread.add (σ : Spread s) (τ : Spread t) : Spread (s.add t) :=
  (σ.sub (Spread.zero.sub τ)).of_eq (by simp)

/-- Price cannot increase by these substitutions. -/
lemma Spread.price_le (σ : Spread s) (g : File p) : price (load s g) ≤ price g := by
  let l := line (spine (load s g))
  obtain ⟨f,e⟩ := σ l (spine g)
  exact height_transport _ _ _ _ f (sol_load s g _ _ _ (fun c i => e _ (leg c i)))

lemma Spread.scope_le (σ : Spread s) (g : File p) (x : Sigil p A) :
    scope (load s g) (act s x) ≤ scope g x := by
  let l := line (spine (load s g) ⊔ keysOf (act s x))
  obtain ⟨f,e⟩ := σ l (spine g ⊔ keysOf x)
  exact reach_transport _ _ _ _ f _ _
    (sol_load s g _ _ _ (fun c i => e _ ((leg c i).trans le_sup_left)))
    (e x le_sup_right)

end OAI.NumberTheory.EllipticRank.PlateBuild
