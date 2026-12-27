module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Canvas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Strand.Strand

/-! Coordinates for pairs and triples. Assembly of an implicit-function problem. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom.Strand

open Ctx

variable {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
variable {X : Sch R} {C : Ctx X}
variable {U : Two C.Code} {V : Three C.Code}
variable {B : Type 1} [CommRing B]
variable {n : ℕ}

abbrev I (H : Two (Cloth C)) := H.1.I ⊕ H.2.I
abbrev J (P : Three (Cloth C)) := P.1.I ⊕ P.2.1.I ⊕ P.2.2.I

def few (H : Two (Cloth C)) (u : Screen C B f) (x : I H → S) : Two B :=
  (H.1.showAt u (x ∘ Sum.inl), H.2.showAt u (x ∘ Sum.inr))

def many (P : Three (Cloth C)) (u : Screen C B f) (y : J P → S) : Three B :=
  (P.1.showAt u (y ∘ Sum.inl),
   P.2.1.showAt u (y ∘ Sum.inr ∘ Sum.inl),
   P.2.2.showAt u (y ∘ Sum.inr ∘ Sum.inr))

def Fits (U : Two C.Code) (H : Two (Cloth C)) : Prop :=
  Cloth.Basis U.1 H.1 ∧ Cloth.Basis U.2 H.2

def Tracks (V : Three C.Code) (P : Three (Cloth C)) : Prop :=
  Cloth.Basis V.1 P.1 ∧ Cloth.Basis V.2.1 P.2.1 ∧ Cloth.Basis V.2.2 P.2.2

def Toned (V : Three C.Code) (P : Three (Cloth C)) : Prop :=
  Cloth.Mono V.1 P.1 ∧ Cloth.Mono V.2.1 P.2.1 ∧ Cloth.Mono V.2.2 P.2.2

variable {H : Two (Cloth C)} {P : Three (Cloth C)}

lemma Tracks.toned (h : Tracks V P) : Toned V P :=
  ⟨h.1.mono,h.2.1.mono,h.2.2.mono⟩

lemma Tracks.triple (h : Tracks V P) (y : J P → R) : Triple V (many P (.home C) y) :=
  ⟨h.toned.1.tone _,h.toned.2.1.tone _,h.toned.2.2.tone _⟩

lemma Toned.bc (h : Toned V P) (f : R →+* S) (y : J P → S) :
    Triple (tri (Code.bc f) V) (many P (.bc C f) y) :=
  ⟨h.1.bc ..,h.2.1.bc ..,h.2.2.bc ..⟩

lemma Fits.pair (h : Fits U H) (x : I H → R) : Pair U (few H (.home C) x) :=
  ⟨h.1.mono.tone _,h.2.mono.tone _⟩

lemma Fits.onto (h : Fits U H) {x} (p : Pair U x) : ∃ z, few H (.home C) z = x := by
  obtain ⟨u,e⟩ := h.1.onto _ p.left
  obtain ⟨v,d⟩ := h.2.onto _ p.right
  exact ⟨Sum.elim u v,Prod.ext e d⟩

lemma Tracks.onto (h : Tracks V P) {y} (p : Triple V y) : ∃ z, many P (.home C) z = y := by
  obtain ⟨u,e⟩ := h.1.onto _ p.left
  obtain ⟨v,d⟩ := h.2.1.onto _ p.right
  obtain ⟨w,t⟩ := h.2.2.onto _ p.cross
  exact ⟨Sum.elim u (Sum.elim v w),Prod.ext e (Prod.ext d t)⟩

lemma Tracks.inj (h : Tracks V P) : Function.Injective (many P (.home C)) :=
  fun _ _ e => funext fun
    | .inl i => congrFun (h.1.inj (congrArg Prod.fst e)) i
    | .inr (.inl i) => congrFun (h.2.1.inj (congrArg (·.2.1) e)) i
    | .inr (.inr i) => congrFun (h.2.2.inj (congrArg (·.2.2) e)) i

def Script (n : ℕ) (H : Two (Cloth C)) (P : Three (Cloth C))
    (G : pageMap R (I H) (J P)) : Prop :=
  ∀ {S : Type} [CommRing S] {f : R →+* S} {B : Type 1} [CommRing B]
      (u : Screen C B f) (x : I H → S),
    many P u (G.app f x) = claim n (few H u x)

lemma write_script (h : Fits U H) (p : Tracks (claim n U) P) : ∃ G, Script n H P G := by
  have l := h.1.mono.band (I := I H) Sum.inl
  have r := h.2.mono.band (I := I H) Sum.inr
  obtain ⟨F,s⟩ := p.1.plot (l.many (n+1))
  obtain ⟨G,t⟩ := p.2.1.plot (r.many (n+1))
  obtain ⟨K,v⟩ := p.2.2.plot (l.mul r)
  simp only [Stroke.tint_many,Stroke.tint_mul,Cloth.tint_band] at s t v
  exact ⟨cap F (cap G K),fun u x => Prod.ext (s u x) (Prod.ext (t u x) (v u x))⟩

def Tax (n : ℕ) (P : Three (Cloth C)) (Q : Cloth C) (d : R)
    (F : pageMap R (J P) Q.I) : Prop :=
  ∀ {S : Type} [CommRing S] {f : R →+* S} {B : Type 1} [CommRing B]
      (u : Screen C B f) (x : J P → S),
    Q.showAt u (F.app f x) = u.salt (f d) * fee n (many P u x)

lemma write_tax (h : Toned V P) (e : V.1 * V.2.1 = V.2.2^(n+1))
    {d : R} {Q} (q : Cloth.Covers (V.1 * V.2.1) d Q) :
    ∃ F, Tax n P Q d F := by
  have l := h.1.band (I := J P) Sum.inl
  have r := h.2.1.band (I := J P) (Sum.inr ∘ Sum.inl)
  have c := h.2.2.band (I := J P) (Sum.inr ∘ Sum.inr)
  obtain ⟨F,hF⟩ := q.plot ((l.mul r).sub ((c.many _).change e.symm))
  refine ⟨F,fun u x => ?_⟩
  rw [hF,Stroke.tint_sub,Stroke.tint_mul,Stroke.tint_many]
  rfl

def j2 (x y : Two B) : Two (Twin B) := (jet x.1 y.1, jet x.2 y.2)
def j3 (x y : Three B) : Three (Twin B) := (jet x.1 y.1,jet x.2.1 y.2.1,jet x.2.2 y.2.2)

omit [CommRing S] in
lemma couple {L : Type} (x y : L → S) {K : Type} (p : K → L) :
    dab x y ∘ p = dab (x ∘ p) (y ∘ p) := rfl

lemma jet_few (u : Screen C B f) (x y : I H → S) :
    few H u.duo (dab x y) = j2 (few H u x) (few H u y) := by
  rw [few,couple,couple,Cloth.jet_show,Cloth.jet_show]
  rfl

lemma jet_many (u : Screen C B f) (x y : J P → S) :
    many P u.duo (dab x y) = j3 (many P u x) (many P u y) := by
  rw [many,couple,couple,couple,Cloth.jet_show,Cloth.jet_show,Cloth.jet_show]
  rfl

lemma jet_claim (x y : Two B) :
    tri TrivSqZeroExt.snd (claim n (j2 x y)) = dg n x y := by
  simp [tri,claim,j2,TrivSqZeroExt.snd_pow,dg,mul_assoc,add_comm]
  exact mul_comm ..

lemma jet_fee (x y : Three B) :
    (fee n (j3 x y)).snd = df n x y := by
  simp [fee,j3,TrivSqZeroExt.snd_pow,df,mul_assoc,add_comm]
  exact mul_comm ..

variable {k : Type} [Field k] {g : R →+* k}

lemma Script.rate {G} (h : Script n H P G) (u : Screen C B g) (x y : I H → k) :
    many P u (slope g G x y) = dg n (few H u x) (few H u y) := by
  have e := h u.duo (dab x y)
  rw [page_duo,jet_many,jet_few] at e
  rw [← jet_claim, ← e]
  rfl

lemma Tax.rate {Q d F} (h : Tax n P Q d F) (u : Screen C B g) (x y : J P → k) :
    Q.showAt u (slope g F x y) = u.salt (g d) * df n (many P u x) (many P u y) := by
  have e := h u.duo (dab x y)
  rw [page_duo,Cloth.jet_show,jet_many] at e
  have ee := congrArg TrivSqZeroExt.snd e
  rw [TrivSqZeroExt.snd_mul,jet_fee] at ee
  simpa [inc,Screen.duo,twinMap] using ee

section
variable {Y : Sch k} {D : Ctx Y} {U : Two D.Code}
variable {P : Three (Cloth D)} {Q : Cloth D}

structure Snip (n : ℕ) (U : Two D.Code) (G : Gate Y) : Prop where
  positive : n ≠ 0
  unit : IsUnit (↑(n+1:ℕ):k)
  pair : ∃ x : Two D.Palette, Pair U x ∧ Cuts x.1 x.2
  ac_left : G.Acyclic U.1
  ac_right : G.Acyclic U.2
  gen : Generated (target n U)

lemma score [IsAlgClosed k] {G : Gate Y} (a : Snip n U G)
    {H} (h : Fits U H) (p : Tracks (claim n U) P)
    (q : Cloth.Basis (target n U) Q)
    (F : pageMap R (J P) Q.I) {d : k} (hd : d ≠ 0)
    (ee : ∀ x, Q.showHome (F.app g x) = d • fee n (many P (.home D) x))
    (es : ∀ x y, Q.showHome (slope g F x y) =
      d • df n (many P (.home D) x) (many P (.home D) y)) :
    ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (b : T →+* k),
      b.comp a = g ∧ Etale (spMap a) ∧
      ∃ y : J P → T, F.app a y = (fun _ => 0) ∧
        ∃ x, Pair U x ∧ Cuts (claim n x).1 (claim n x).2.1 ∧
          many P (.home D) (b ∘ y) = claim n x := by
  obtain ⟨_,pair₀,cut₀⟩ := a.pair
  obtain ⟨z,rfl⟩ := h.onto pair₀
  obtain ⟨N,s⟩ := write_script h p
  have zero : Q.showHome (fun _ => 0) = 0 := Q.showAt_zero _
  have e (t) : F.app g (N.app (.id k) t) = (fun _ => 0) :=
    q.inj (by rw [ee,zero,s,free,smul_zero])


  have sv : Function.Surjective (slope g F (N.app (.id k) z)) := by
    intro w
    obtain ⟨_,tr,price⟩ := pay G pair₀ cut₀ a.unit a.ac_left a.ac_right
      ((q.mono.tone w).smul d⁻¹)
    obtain ⟨v,rfl⟩ := p.onto tr
    exact ⟨v,q.inj (by rw [es,s,price,smul_smul,mul_inv_cancel₀ hd,one_smul])⟩

  have ex (v) (hv : slope g F (N.app (.id k) z) v = 0) : ∃ w, slope (.id k) N z w = v := by
    have b := es (N.app (.id k) z) v
    change _ = (fun _ => 0) at hv
    rw [s,hv,zero] at b
    obtain ⟨_,pr,se⟩ := exactness G pair₀ cut₀ a.unit (p.triple v)
      ((smul_eq_zero.mp b.symm).resolve_left hd)
    obtain ⟨w,rfl⟩ := h.onto pr
    exact ⟨w,p.inj (by rw [s.rate,se])⟩

  obtain ⟨T,_,r,b,bg,et,y,t,w,j,sur⟩ := cast_off F N z e sv ex
  refine ⟨T,_,_,_,bg,et,y,w,_,h.pair t,cut_of_pays a.positive a.gen ?_,by rw [j,s]⟩
  intro x hx
  obtain ⟨v,hv⟩ := q.onto _ (hx.smul d)
  obtain ⟨u,rfl⟩ := sur v
  rw [es,s] at hv
  exact ⟨_,smul_right_injective _ hd hv⟩

end

end BSD.Common.Loom.Strand

end OAI.NumberTheory.BirchSwinnertonDyer
